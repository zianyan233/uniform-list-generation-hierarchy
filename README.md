# Uniform List Generation Does Not Decompose

Yuanhongde Wang · [ORCID](https://orcid.org/0009-0002-0915-1481) · Preprint 1.0.0

[Paper (4 pages)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean theorem](lean/Hierarchy.lean) · [Results](RESULT.json)

**Does uniform generation with a list of k guesses require a decomposition into k uniformly generatable classes?** No, except at k = 1. At every k ≥ 2 the counterexample uses only infinite unary regular languages. Even a finite cover allowing k − 1 guesses per component is impossible.

The two questions are in the conference PDF of [Charikar, Pabbaraju and Tewari, COLT 2026, §5, p.13](https://proceedings.mlr.press/v336/charikar26a.html), not their main theorem about identifying languages. We use the distinct-observation uniform guarantee of [Li, Raman and Tewari, COLT 2025, Def. 3](https://proceedings.mlr.press/v291/raman25a.html). At every round at or after reaching the threshold, at least one simultaneous guess must be a target word outside the teacher's history. There is no guess-by-guess feedback.

## The answers

1. **Exact threshold.** For a nonempty subfamily with finite common core X, delete X from every member. If no k strings hit all these residual languages, count |X|. Take the supremum, using zero for no such cores. The least positive threshold is exactly one plus this supremum, including infinity. The intersected subfamily can be infinite. One slot recovers ordinary closure dimension.
2. **Strict hierarchy.** Index languages by words in finite cubes. Give each combinatorial line an arbitrarily large shared block of markers and each word private points. The initial observation leaves at most k candidates. Yet under any finite coloring of the languages, Hales–Jewett furnishes a monochromatic line with a sufficiently large block. After the block is observed, all k residual languages there are disjoint. The unary encoding is one arithmetic progression plus finitely many exceptional lengths per language.

## Proof map

- [Uniform](lean/Uniform.lean), [Stream](lean/Stream.lean) and [Padding](lean/Padding.lean): arbitrary ordered histories, residual transversals, crossing time on streams, distinct fresh padding.
- [Closure](lean/Closure.lean): k = 1 specialization, common-threshold coloring and pooling.
- [Markers](lean/Markers.lean) and [Cubes](lean/Cubes.lean): incidence scheme, uniqueness of the line through two of its vertices, lower bound including all off-line markers, Mathlib's finite Hales–Jewett theorem.
- [Recode](lean/Recode.lean), [Codes](lean/Codes.lean), [Regular](lean/Regular.lean) and [Unary](lean/Unary.lean): injective relabeling, unary arithmetic and an explicit clipped-counter DFA.
- [Hierarchy](lean/Hierarchy.lean): main statements. The abstract theorems concern arbitrary generators; the specific computable numbering and the algorithm in the paper are not extracted code. The infinite-subfamily example and enumeration convention are explained in the paper.

## Reproduction

From the repository root, with Python 3.10+ (no third-party packages) and Lean's elan toolchain manager:

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
(cd lean && lake exe cache get)
bash verification/lean.sh
(cd lean && lake build UniformListGeneration)
```

Lean v4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. First fetch requires network access. The wrapper checks source filters, uses fresh local object files in dependency order and treats warnings as errors. Its [log](verification/lean-output.txt) lists all 43 axiom probes (39 standard trio, 2 only propext and Quot.sound, 2 none). No extra axioms.

[Python output](verification/python-output.txt) includes a direct-vs-static comparison over 65,535 nonempty families, all 146,416 vertex pairs across 34 cubes, exact branching on four small two-color instances, and unary decoding on 13,616 histories. Finite checks are not substitutes for asymptotic proofs.

**Scope.** This is not a result about identification rates, randomized feedback or the computational complexity of optimal generation. AI tools assisted substantially in mathematical exploration, writing, formalization and checking. This preprint has not been peer reviewed.
