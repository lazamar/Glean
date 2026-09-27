/*
 * Copyright (c) Meta Platforms, Inc. and affiliates.
 * All rights reserved.
 *
 * This source code is licensed under the BSD-style license found in the
 * LICENSE file in the root directory of this source tree.
 */

#include "glean/rts/factset.h"
#include "glean/rts/binary.h"

namespace facebook {
namespace glean {
namespace rts {

struct FactSet::Index {
  /// Type of index maps
  using map_t = std::map<folly::ByteRange, const Fact*>;

  /// Type of index maps with synchronised access
  using entry_t = folly::Synchronized<map_t>;

  entry_t& operator[](Pid pid) {
    auto ulock = index.ulock();
    if (const auto p = ulock->lookup(pid)) {
      return **p;
    } else {
      auto wlock = ulock.moveFromUpgradeToWrite();
      auto q = new entry_t;
      (*wlock)[pid].reset(q);
      return *q;
    }
  }

  folly::Synchronized<DenseMap<Pid, std::unique_ptr<entry_t>>> index;
};

FactSet::FactSet(Id start) : facts(start) {}
FactSet::FactSet(FactSet&&) noexcept = default;
FactSet& FactSet::operator=(FactSet&&) = default;
FactSet::~FactSet() noexcept = default;

size_t FactSet::allocatedMemory() const noexcept {
  size_t n = facts.allocatedMemory() + keys.allocatedMemory();
  for (const auto& k : keys) {
    n += k.second.getAllocatedMemorySize();
  }
  return n;
}

size_t FactSet::Facts::allocatedMemory() const noexcept {
  size_t n = facts.capacity() * sizeof(facts[0]);
  for (const auto& fact : facts) {
    n += fact->size();
  }
  return n;
}

struct FactSet::CachedPredicateStats {
  struct Data {
    /// Cached stats
    PredicateStats stats;

    /// Index in 'facts' up to which we've computed the stats so far. Since
    /// FactSet is append-only, 'stats' are out of date if we have more than
    /// 'upto' facts and we only need to add the new facts to be up to date
    /// again
    size_t upto = 0;
  };
  folly::Synchronized<Data> data;
};

PredicateStats FactSet::predicateStats() const {
  auto ulock = predicate_stats.value().data.ulock();
  if (ulock->upto < facts.size()) {
    auto wlock = ulock.moveFromUpgradeToWrite();
    wlock->stats.reserve(keys.low_bound(), keys.high_bound());
    for (const auto& fact :
         folly::range(facts.begin() + wlock->upto, facts.end())) {
      wlock->stats[fact.type] += MemoryStats::one(fact.clause.size());
    }
    wlock->upto = facts.size();
    return wlock->stats;
  } else {
    return ulock->stats;
  }
}

Id FactSet::idByKey(Pid type, folly::ByteRange key) {
  if (const auto p = keys.lookup(type)) {
    const auto i = p->find(key);
    if (i != p->end()) {
      return (*i)->id();
    }
  }
  return Id::invalid();
}

Pid FactSet::typeById(Id id) {
  if (id >= facts.startingId()) {
    const auto i = distance(facts.startingId(), id);
    if (i < facts.size()) {
      return facts[i].type;
    }
  }
  return Pid::invalid();
}

bool FactSet::factById(Id id, std::function<void(Pid, Fact::Clause)> f) {
  if (id >= facts.startingId()) {
    const auto i = distance(facts.startingId(), id);
    if (i < facts.size()) {
      f(facts[i].type, facts[i].clause);
      return true;
    }
  }
  return false;
}

Interval FactSet::count(Pid pid) const {
  const auto p = keys.lookup(pid);
  return p ? p->size() : 0;
}

std::unique_ptr<FactIterator> FactSet::enumerate(Id from, Id upto) {
  struct Iterator final : FactIterator {
    using iter_t = FactSet::const_iterator;
    iter_t pos;
    const iter_t end;

    Iterator(iter_t p, iter_t e) : pos(p), end(e) {}

    void next() override {
      assert(pos != end);
      ++pos;
    }

    Fact::Ref get(Demand) override {
      return pos != end ? *pos : Fact::Ref::invalid();
    }

    std::optional<Id> lower_bound() override {
      return std::nullopt;
    }
    std::optional<Id> upper_bound() override {
      return std::nullopt;
    }
  };

  return std::make_unique<Iterator>(
      lower_bound(from), upto ? lower_bound(upto) : end());
}

std::unique_ptr<FactIterator> FactSet::enumerateBack(Id from, Id downto) {
  struct BackIterator final : FactIterator {
    using iter_t = FactSet::const_iterator;
    iter_t pos;
    const iter_t end;

    BackIterator(iter_t p, iter_t e) : pos(p), end(e) {}

    void next() override {
      assert(pos != end);
      --pos;
    }

    Fact::Ref get(Demand) override {
      if (pos != end) {
        auto i = pos;
        --i;
        return *i;
      } else {
        return Fact::Ref::invalid();
      }
    }

    std::optional<Id> lower_bound() override {
      return std::nullopt;
    }
    std::optional<Id> upper_bound() override {
      return std::nullopt;
    }
  };

  return std::make_unique<BackIterator>(
      from ? lower_bound(from) : end(), lower_bound(downto));
}

std::unique_ptr<FactIterator>
FactSet::seek(Pid type, folly::ByteRange start, size_t prefix_size) {
  struct SeekIterator : FactIterator {
    explicit SeekIterator(Index::map_t::iterator b, Index::map_t::iterator e)
        : current(b), end(e) {}

    void next() override {
      assert(current != end);
      ++current;
    }

    Fact::Ref get(Demand) override {
      return current != end ? current->second->ref() : Fact::Ref::invalid();
    }

    std::optional<Id> lower_bound() override {
      return std::nullopt;
    }
    std::optional<Id> upper_bound() override {
      return std::nullopt;
    }

    Index::map_t::const_iterator current;
    const Index::map_t::const_iterator end;
  };

  assert(prefix_size <= start.size());

  if (const auto p = keys.lookup(type)) {
    auto& entry = index.value()[type];
    // Check if the entry is up to date (i.e., has the same number of items as
    // the key hashmap). If it doesn't, add the missing facts. Facts are never
    // removed, and inserting into a std::map doesn't invalidate iterators,
    // so iterators from earlier seeks remain valid. This matters for
    // recursive queries, which derive facts of a predicate while searching
    // for facts of the same predicate.
    //
    // The entry holds the first map.size() facts of the predicate in id
    // order, so the missing facts are the ones after those. Recursive queries
    // alternate between adding facts and seeking, so adding all the facts
    // of the predicate every time would take quadratic time.
    if (!entry.withRLock([&](auto& map) { return map.size() == p->size(); })) {
      entry.withWLock([&](auto& map) {
        if (map.size() != p->size()) {
          const auto& ids = *idsOf(type);
          for (auto i = map.size(); i < ids.size(); ++i) {
            const Fact* fact = facts.get(distance(facts.startingId(), ids[i]));
            map.insert({fact->key(), fact});
          }
        }
      });
    }
    // The map for a pid is only created once so this is safe. We are *not*
    // thread safe with respect to concurrent modifications of the FactSet
    // as per spec.
    auto& map = entry.unsafeGetUnlocked();

    const auto next =
        binary::lexicographicallyNext({start.data(), prefix_size});
    return std::make_unique<SeekIterator>(
        map.lower_bound(start),
        next.empty() ? map.end() : map.lower_bound(binary::byteRange(next)));
  } else {
    return std::make_unique<EmptyIterator>();
  }
}

std::unique_ptr<FactIterator> FactSet::seek(
    Pid type,
    folly::ByteRange prefix,
    std::optional<Fact::Ref> restart) {
  if (restart.has_value()) {
    auto id = restart.value().id;
    if (id < facts.startingId() || id >= facts.startingId() + facts.size()) {
      error("seek: restart Id not within set");
    }
    auto key = facts[id - facts.startingId()].clause.key();
    return seek(type, key, prefix.size());
  } else {
    return seek(type, prefix, prefix.size());
  }
}

std::unique_ptr<FactIterator> FactSet::seekWithinSection(
    Pid type,
    folly::ByteRange prefix,
    Id from,
    Id to,
    std::optional<Fact::Ref> restart) {
  if (from <= startingId() && firstFreeId() <= to) {
    return seek(type, prefix, restart);
  }

  // Recursive queries search for the facts derived in particular rounds of
  // their evaluation, which are the facts in a range of ids.
  if (restart.has_value()) {
    error("FactSet::seekWithinSection: can't restart a bounded seek");
  }
  const auto count = keys.lookup(type) ? keys.lookup(type)->size() : 0;
  const auto lo = std::max(from, startingId());
  const auto hi = std::min(to, firstFreeId());
  if (count == 0 || hi <= lo) {
    return std::make_unique<EmptyIterator>();
  }
  if (prefix.empty()) {
    return factsWithin(type, lo, hi);
  } else {
    return FactIterator::filter(
        seek(type, prefix, prefix.size()),
        [lo, hi](Id id) { return lo <= id && id < hi; });
  }
}

struct FactSet::IdIndex {
  struct Data {
    /// The ids of the facts of each predicate. std::unordered_map doesn't
    /// move its values, so iterators can keep a reference to a vector while
    /// facts are added.
    std::unordered_map<Pid, std::vector<Id>, folly::hasher<Pid>> ids;

    /// Index in 'facts' up to which 'ids' is up to date
    size_t upto = 0;
  };
  folly::Synchronized<Data> data;
};

std::unique_ptr<FactIterator> FactSet::factsWithin(Pid type, Id from, Id to) {
  struct Iterator final : FactIterator {
    // Positions in 'ids' rather than iterators, because facts (and so ids)
    // can be added while we iterate, which can reallocate the vector.
    Iterator(const Facts& f, const std::vector<Id>& i, size_t p, size_t e)
        : facts(f), ids(i), pos(p), end(e) {}

    void next() override {
      assert(pos < end);
      ++pos;
    }

    Fact::Ref get(Demand) override {
      return pos < end ? facts[distance(facts.startingId(), ids[pos])]
                       : Fact::Ref::invalid();
    }

    std::optional<Id> lower_bound() override {
      return std::nullopt;
    }
    std::optional<Id> upper_bound() override {
      return std::nullopt;
    }

    const Facts& facts;
    const std::vector<Id>& ids;
    size_t pos;
    const size_t end;
  };

  const auto p = idsOf(type);
  if (p == nullptr) {
    return std::make_unique<EmptyIterator>();
  }
  const auto& ids = *p;
  const auto begin = std::lower_bound(ids.begin(), ids.end(), from);
  const auto end = std::lower_bound(begin, ids.end(), to);
  return std::make_unique<Iterator>(
      facts, ids, begin - ids.begin(), end - ids.begin());
}

const std::vector<Id>* FactSet::idsOf(Pid type) {
  auto wlock = id_index.value().data.wlock();
  for (auto i = wlock->upto; i < facts.size(); ++i) {
    const auto fact = facts[i];
    wlock->ids[fact.type].push_back(fact.id);
  }
  wlock->upto = facts.size();

  const auto p = wlock->ids.find(type);
  return p == wlock->ids.end() ? nullptr : &p->second;
}

Id FactSet::define(Pid type, Fact::Clause clause, Id) {
  if (clause.key_size > Fact::MAX_KEY_SIZE) {
    error("key too large: {}", clause.key_size);
  }
  const auto next_id = firstFreeId();
  auto fact = facts.alloc(next_id, type, clause);
  auto& key_map = keys[type];
  const auto r = key_map.insert(fact.get());
  if (r.second) {
    facts.commit(std::move(fact));
    return next_id;
  } else {
    return fact->value() == (*r.first)->value() ? (*r.first)->id()
                                                : Id::invalid();
  }
}

FactSet::Serialized FactSet::serialize() const {
  binary::Output output;
  for (auto fact : *this) {
    fact.serialize(output);
  }
  return {startingId(), size(), std::move(output)};
}

///
// Serialize facts in the order given by the input range. Preconditions:
//
// * The order must mention only fact IDs in this set.
// * The facts in the set cannot refer to each other (because then we
//   would need to substitute in addition to reordering)
//
// The ordering can omit facts. This is useful for filtering a FactSet,
// see Glean/Query/UserQuery.hs.
//
FactSet::Serialized FactSet::serializeReorder(
    folly::Range<const uint64_t*> order) const {
  binary::Output output;
  for (auto i : order) {
    assert(
        i >= startingId().toWord() && i - startingId().toWord() < facts.size());
    facts[i - startingId().toWord()].serialize(output);
  }

  return {startingId(), order.size(), std::move(output)};
}

namespace {

template <typename F>
std::pair<binary::Output, size_t> substituteFact(
    const Inventory& inventory,
    Predicate::Rename<F>& substitute,
    Fact::Ref fact) {
  auto predicate = inventory.lookupPredicate(fact.type);
  CHECK_NOTNULL(predicate);
  binary::Output clause;
  uint64_t key_size;
  predicate->substitute(substitute, fact.clause, clause, key_size);
  return {std::move(clause), key_size};
}

} // namespace

/*
  How rebasing works:

              |----------batch-----------|
   ...........|---global---|----local----|.......... ---> increasing fact IDs
             /              \             \
            /     subst      \             \
           /    maps these    \             \
          /                    \             \
   ......|----------------------|--new batch--|......
                        -->|    |<--
                           offset

  After applying a substitution to "batch", we have
    - global facts that are mapped by the substitution. We no longer
      have to keep those.
    - local facts that might now refer to global facts

  Local facts must be adjusted by "offset" so they don't overlap with
  global facts.
*/

std::pair<FactSet, Substitution> FactSet::rebase(
    const Inventory& inventory,
    const Substitution& subst,
    Store& global) const {
  if (subst.start() > firstFreeId() ||
      subst.size() > distance(subst.start(), firstFreeId())) {
    error(
        "rebase: substitution of {} ids at {} extends beyond the fact set end {}",
        subst.size(),
        subst.start(),
        firstFreeId());
  }
  const auto new_start = subst.firstFreeId();
  auto substitute =
      Predicate::Rename([&subst](Id id, Pid) { return subst.subst(id); });

  const auto split = lower_bound(subst.finish());

  for (auto fact : folly::range(begin(), split)) {
    auto r = substituteFact(inventory, substitute, fact);
    global.insert(
        {subst.subst(fact.id),
         fact.type,
         Fact::Clause::from(r.first.bytes(), r.second)});
  }

  // build a substitution that covers the whole of the FactSet,
  // by copying the original substitution into the lower part
  // and then filling the upper part as we add facts below.
  const auto subst_end = firstFreeId();

  std::vector<Id> rebase_ids(distance(subst.start(), subst_end));
  subst.with([&](Id /* base */, const std::vector<Id>& items) {
    std::copy(items.begin(), items.end(), rebase_ids.begin());
  });
  MutableSubstitution localSubst(subst.start(), rebase_ids);

  auto substituteLocal = Predicate::Rename(
      [&localSubst](Id id, Pid) { return localSubst.subst(id); });

  FactSet local(new_start);
  for (auto fact : folly::range(split, end())) {
    auto r = substituteFact(inventory, substituteLocal, fact);

    const auto clause = Fact::Clause::from(r.first.bytes(), r.second);
    const auto old_id = fact.id;
    auto new_id = local.define(fact.type, clause);

    // in case of same key, but different values after substitution
    // we ignore the later definition.
    if (!new_id) {
      new_id = local.idByKey(fact.type, clause.key());
    }

    localSubst.set(old_id, new_id);
  }

  return std::make_pair<FactSet, Substitution>(
      std::move(local), localSubst.freeze());
}

void FactSet::append(FactSet other) {
  assert(appendable(other));

  facts.append(std::move(other.facts));

  keys.merge(std::move(other.keys), [](auto& left, const auto& right) {
    left.insert(right.begin(), right.end());
  });
}

bool FactSet::appendable(const FactSet& other) const {
  if (empty() || other.empty()) {
    return true;
  }

  if (firstFreeId() != other.startingId()) {
    return false;
  }

  for (const auto& k : other.keys) {
    if (const auto* p = keys.lookup(k.first)) {
      for (auto i = k.second.begin(); i != k.second.end(); ++i) {
        if (p->contains((*i)->key())) {
          return false;
        }
      }
    }
  }

  return true;
}

bool FactSet::sanityCheck() const {
  // TODO: implement
  return true;
}

} // namespace rts
} // namespace glean
} // namespace facebook
