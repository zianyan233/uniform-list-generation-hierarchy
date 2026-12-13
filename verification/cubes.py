"""Finite checks only: incidence, all pair overlaps, and a color obstruction.

We generate lines by words over one extra symbol, then reconstruct each line
from every pair of its points. Independent Boolean mask search exhausts both
branches at each undecided vertex. No asymptotic claim uses these cutoffs.
"""
from itertools import combinations, product
import json

if not __debug__:
    raise SystemExit("Python assertions disabled")


def geometry(k, d):
    vertices = list(product(range(k), repeat=d))
    index = {v: i for i, v in enumerate(vertices)}
    edges = []
    memberships = [set() for _ in vertices]
    owner = {}
    for pattern in product(range(k + 1), repeat=d):
        if k not in pattern:
            continue
        edge = tuple(index[tuple(a if b == k else b for b in pattern)] for a in range(k))
        assert len(set(edge)) == k
        for i in edge:
            memberships[i].add(len(edges))
        for i, j in combinations(edge, 2):
            assert (i, j) not in owner and (j, i) not in owner
            owner[i, j] = len(edges)
            assert tuple(a if a == b else k
                         for a, b in zip(vertices[i], vertices[j])) == pattern
        edges.append(edge)
    assert len(edges) == (k + 1)**d - k**d
    for i, j in combinations(range(len(vertices)), 2):
        common = memberships[i] & memberships[j]
        claim = owner.get((i, j), owner.get((j, i)))
        assert common == (set() if claim is None else {claim})
        if k == 2:
            comparable = all(a <= b for a, b in zip(vertices[i], vertices[j]))
            assert bool(common) == comparable
    return vertices, edges


def two_colors(k, d):
    """Look for a coloring with no monochromatic line, using propagation."""
    vertices, lines = geometry(k, d)
    n = len(vertices)
    masks = [sum(1 << p for p in line) for line in lines]
    full = (1 << n) - 1
    nodes = 0

    def rec(a, b):
        nonlocal nodes
        nodes += 1
        while True:
            force_a = force_b = 0
            score = [0] * n
            for mask in masks:
                if mask & a and mask & b:
                    continue
                left = mask & ~(a | b)
                if not left:
                    return None
                if not left & (left - 1):
                    if mask & a:
                        force_b |= left
                    else:
                        force_a |= left
                else:
                    bonus = 1 << (k - left.bit_count())
                    while left:
                        bit = left & -left
                        score[bit.bit_length() - 1] += bonus
                        left ^= bit
            if force_a & force_b:
                return None
            if force_a | force_b:
                a |= force_a
                b |= force_b
            else:
                break
        if max(score) == 0:
            # Every line already has both colors. Complete unused vertices.
            return full ^ b
        bit = 1 << score.index(max(score))
        trial = rec(a | bit, b)
        if trial is None:
            return rec(a, b | bit)
        return trial

    # Color swap sends vertex zero to the first color without affecting validity.
    witness = rec(1, 0)
    if witness is not None:
        assert all(0 < (mask & witness).bit_count() < k for mask in masks)
    return {"k": k, "d": d, "nodes": nodes, "coloring": witness}


def main():
    counts = {"vertices": 0, "lines": 0, "pairs": 0, "cubes": 0}
    for k, top in [(2, 8), (3, 5), (4, 4), (5, 3), (6, 3), (7, 2), (8, 2)]:
        for d in range(top + 1):
            vertices, lines = geometry(k, d)
            counts["vertices"] += len(vertices)
            counts["lines"] += len(lines)
            counts["pairs"] += len(vertices) * (len(vertices) - 1) // 2
            counts["cubes"] += 1
    trials = [two_colors(k, d) for k, d in [(2, 1), (2, 2), (3, 3), (3, 4)]]
    assert [t["coloring"] is not None for t in trials] == [True, False, True, False]
    print(json.dumps(dict(geometry=counts, two_colors=trials), sort_keys=True))


if __name__ == "__main__":
    main()
