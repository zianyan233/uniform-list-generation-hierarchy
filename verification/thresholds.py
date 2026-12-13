"""All families of subsets of four markers, with disjoint infinite private tails.

Independently optimize each positive sample by enumerating fresh marker guesses
plus one private guess per uncovered target.  Compare with obstructions obtained
by a pivot-language cover recursion and a max-over-all-subfamilies transform.
A sample containing any private point always leaves at most one target.
"""
from functools import lru_cache
import json

if not __debug__:
    raise SystemExit("Python assertions disabled")

M = 4
MARKS = 1 << M
FAMILIES = 1 << MARKS
ALL = MARKS - 1
agrees = [sum(1 << i for i in range(MARKS) if i & s == s) for s in range(MARKS)]


@lru_cache(None)
def cost(family, forbidden):
    """Disjoint private tails; singleton guesses are always available."""
    if family == 0:
        return 0
    pivot = family & -family
    best = 1 + cost(family ^ pivot, forbidden)
    for r in range(M):
        m = 1 << r
        if not (forbidden & m) and (pivot & agrees[m]):
            best = min(best, 1 + cost(family & ~agrees[m], forbidden))
    return best


def static():
    # Width w indexed by DISTINCT sample threshold d.  Width 1 suffices
    # when there is no troublesome core.  Zero-sized cores do not matter.
    rows = [[1] * M for _ in range(FAMILIES)]
    for j in range(1, FAMILIES):
        if j.bit_count() == 1:
            continue  # Its private tail belongs to the intersection.
        core = ALL
        for i in range(MARKS):
            if j >> i & 1:
                core &= i
        if core:
            q = cost(j, core)
            assert q >= 2
            for a in range(core.bit_count()):
                rows[j][a] = q
    for i in range(MARKS):
        bit = 1 << i
        for j in range(FAMILIES):
            if j & bit:
                big, small = rows[j], rows[j ^ bit]
                for a in range(M):
                    if small[a] > big[a]:
                        big[a] = small[a]
    return rows


# Avoid marker bitspace DP in the direct search. Each admissible mask
# stands for a set of fresh markers and uniquely determines who still
# needs a private guess.
options = {s: [(r.bit_count(), sum(1 << v for v in range(MARKS) if not v & r))
               for r in range(MARKS) if not r & s]
           for s in range(1, MARKS)}


def direct(j):
    out = [1] * M
    for s, choices in options.items():
        f = j & agrees[s]
        if not f:
            continue
        q = min(a + (f & need).bit_count() for a, need in choices)
        u = s.bit_count() - 1
        out[u] = max(out[u], q)
    for u in reversed(range(M - 1)):
        out[u] = max(out[u], out[u + 1])
    return out


def main():
    table = static()
    profiles = set()
    for family in range(1, FAMILIES):
        a = direct(family)
        assert a == table[family], (family, a, table[family])
        profiles.add(tuple(a))
    print(json.dumps(dict(families=FAMILIES - 1, thresholds=M * (FAMILIES - 1),
                          sample_masks=(FAMILIES - 1) * (MARKS - 1),
                          profiles=sorted(profiles)), sort_keys=True))


if __name__ == "__main__":
    main()
