# Erdős Problem 629: explicit lower bounds for n(k)

> **Addition, 22 December 2026.** For k = 4 the bound below is superseded: N. Kadalge (zenodo.org/records/25176576, 14 December 2026) shows with a computer-assisted proof that every bipartite graph on at most 32 vertices is 4-choosable, so n(4) ≥ 33.
> We learned of it after publishing. We found no earlier explicit bounds for n(5), …, n(10) as strong as those below.

n(k) is the least number of vertices of a bipartite graph that is not k-choosable. Known: n(2) = 6, n(3) = 14. This repository proves

**n(4) ≥ 26, n(5) ≥ 48, n(6) ≥ 89, n(7) ≥ 168, n(8) ≥ 320, n(9) ≥ 613, n(10) ≥ 1181.**

The best lower bounds that we found before are those for m(k) (property B): 23, 32 (33 claimed in 2026), 64, 128, 263, 538 for k = 4, …, 9. The best upper bound for n(4) is 40. This is a **partial result**; the problem stays open.

- [PROOF.md](PROOF.md): the proof (one page) and what was known. The counting method is due to Goldberg and Russell, who used it for property B.
- `lean/`: complete Lean 4 proof of the lower bounds (Lean 4.37.1, Mathlib v4.37.1), no `sorry`, only the axioms propext, Classical.choice, Quot.sound. The definitions are those of Formal Conjectures. To check: `cd lean`, `lake exe cache get`, `lake build`, `lake env lean Check.lean`.
- `verify.py`: the arithmetic of the corollary and tests of the composition in Python (`python verify.py`).

Found, written and formalised by Claude (Anthropic) at the request of Ivaj. No human mathematician has checked it. Corrections are welcome in the issues.
