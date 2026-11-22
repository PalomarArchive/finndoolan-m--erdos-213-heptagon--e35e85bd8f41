# The Kreisel–Kurz heptagon in Lean 4

Formalisation of the Kreisel–Kurz heptagon in Lean 4: 7 points in the plane, no 3 on a line and
no 4 on a circle, with all 21 distances whole numbers. This is the 7-point case of
[Erdős Problem 213](https://www.erdosproblems.com/213).

Proof of the 2008 7-point solution: the heptagon of diameter 22270 found by Kreisel and Kurz
([Discrete Comput. Geom., 2008](https://doi.org/10.1007/s00454-007-9038-6)).

Every point is (X/2227, Y/2227 · √2002) with X, Y whole numbers. √2002 only shows up squared or
as a shared factor, so all 3 checks become clean whole-number arithmetic that Lean checks
directly: the 21 pairs, 35 triples, and 35 groups of 4.

- `Challenge.lean` is the statement (from DeepMind's
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)).
- `Solution.lean` is the proof of it.
- `Heptagon/` is the actual proof.
- `audit/Axioms.lean` checks that there is no cheating (no `sorry`).

## Build

```bash
lake exe cache get
lake build
lake env lean audit/Axioms.lean
```

## Related work

Epoch AI's
[benchmark run](https://github.com/epoch-research/LeanOpenProblems-results/blob/main/runs/erdos-ultima-alpha-1000usd-t4aijzkukl7718bm/Erdos213.erdos_213/Submission/CentralSeven.lean)
(Sept 2026), which attempted the full problem, also produced a separate Lean proof of the same
statement using a different 7-point set. This repo checks the original Kreisel–Kurz points.

## Authorship

Work done by Finn Doolan, who directed and reviewed the work, using Lean 4 and Claude Code for
code drafting.
