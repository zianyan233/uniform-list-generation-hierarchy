"""An actual uniform decoder for the unary witness; inputs are integer lengths.

The algorithm has no built-in dimension, multiplicity or history bound;
as usual, an actual run is limited by resources. The finite harness separates direct itinerary membership from decoding.
No exponentially long word is materialized as a Python string.
"""
from itertools import count, product
from functools import lru_cache
import json

if not __debug__:
    raise SystemExit("Python assertions disabled")


def vertices(k):
    for total in count():
        for n in range(total + 1):
            d = total - n
            for word in product(range(k), repeat=d):
                yield n, word


def blocks(k):
    # A pattern contains at least one wildcard k.  Unused (t >= n) pairs
    # also have numbers, as in the injection in the Lean proof.
    for total in count():
        for n in range(total + 1):
            for d in range(total - n + 1):
                t = total - n - d
                for pattern in product(range(k + 1), repeat=d):
                    if k in pattern:
                        yield n, pattern, t


def ordinal(seq, x):
    return next(i for i, y in enumerate(seq) if y == x)


def private(index, t):
    return (2 * t + 1) << (index + 1)


@lru_cache(None)
def marker_lookup(k):
    rows = blocks(k)
    prefix = []

    def get(i):
        while i >= len(prefix):
            prefix.append(next(rows))
        return prefix[i]

    return get


def index_of(k, n, word):
    total = n + len(word)
    count_before = sum(k**d for i in range(total) for d in range(i + 1))
    count_before += sum(k**(total - m) for m in range(n))
    rank = 0
    for x in word:
        rank = rank * k + x
    return count_before + rank


@lru_cache(None)
def candidates(k, x):
    if x <= 0:
        return ()
    if x % 2 == 0:
        return ((x & -x).bit_length() - 2,)
    n, pattern, t = marker_lookup(k)(x // 2)
    if t >= n:
        return ()
    return tuple(index_of(k, n, tuple(a if b == k else b for b in pattern))
                 for a in range(k))


def generate(k, history):
    """Exactly k distinct fresh strings, one correct on every valid nonempty history."""
    assert k >= 2
    used = set(history)
    targets = candidates(k, history[0]) if history else []
    out = []
    for v in targets:
        x = next(y for t in count() if (y := private(v, t)) not in used)
        used.add(x)
        out.append(x)
    for x in count(1):
        if len(out) == k:
            return out
        if x not in used:
            out.append(x)


def finite_markers(k, v):
    n, word = v
    valid = set()
    if not n or not word:
        return valid
    # Independent description of an incident line: its nonempty wildcard
    # subset must carry a common letter in this particular word.
    for mask in range(1, 1 << len(word)):
        if len({a for r, a in enumerate(word) if mask >> r & 1}) != 1:
            continue
        pattern = tuple(k if mask >> r & 1 else a for r, a in enumerate(word))
        for t in range(n):
            valid.add(2 * ordinal(blocks(k), (n, pattern, t)) + 1)
    return valid


def main():
    stats = dict(vertices=0, candidate_pairs=0, histories=0, dfa_steps=0)
    for k in (2, 3, 4):
        # All vertices in all cubes n+d <= 4.
        for i, v in enumerate(vertices(k)):
            n, w = v
            if n + len(w) > 4:
                break
            assert i == index_of(k, n, w)
            markers = finite_markers(k, v)
            stats["vertices"] += 1
            residue = 2 << i
            period = 2 * residue
            clip = max(markers, default=0) + 1
            u, z = 0, 0
            probes = sorted(markers) + [private(i, t) for t in range(4)]
            for x in range(clip + 17):
                # Simulate the clipped unary DFA through the cutoff.
                assert (u, z) == (min(x, clip), x % period)
                assert (u in markers or z == residue) == (i in candidates(k, x))
                u, z = min(u + 1, clip), (z + 1) % period
                stats["dfa_steps"] += 1
            for x in probes:
                cand = candidates(k, x)
                assert i in cand and len(cand) == len(set(cand)) <= k
                stats["candidate_pairs"] += len(cand)
                for history in [[x], [x] * 4, [x] + probes, [x] + probes[::-1] + [x]]:
                    out = generate(k, history)
                    assert len(out) == len(set(out)) == k
                    assert set(out).isdisjoint(history)
                    assert any(y in markers or y % period == residue for y in out)
                    stats["histories"] += 1
    print(json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    main()
