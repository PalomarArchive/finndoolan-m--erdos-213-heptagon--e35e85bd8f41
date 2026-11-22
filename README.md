# The Kreisel–Kurz heptagon in Lean

A Lean 4 proof that there are **seven points in the plane, no three on a line and no four on a
circle, with all 21 pairwise distances integers**. This is the seven-point case of
[Erdős Problem 213](https://www.erdosproblems.com/213), stated in Google DeepMind's
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) as
`Erdos213.erdos_213.variants.KK08`. Whether eight such points exist is open.

The points are the heptagon of diameter 22270 found by Kreisel and Kurz,
[*There are integral heptagons, no three points on a line, no four on a circle*](https://doi.org/10.1007/s00454-007-9038-6),
Discrete Comput. Geom. 39 (2008).

## How the proof works

Every point has the form `(X / 2227, Y / 2227 · √2002)` with `X`, `Y` integers. Because `√2002`
only ever appears squared (in distances) or as a common nonzero factor (in the other checks),
all three conditions become integer arithmetic:

| Condition | Reduces to | Cases |
|---|---|---|
| integer distances | `(ΔX)² + 2002·(ΔY)² = (2227·d)²` | 21 pairs |
| no three on a line | the cross product `ΔX₁·ΔY₂ − ΔX₂·ΔY₁ ≠ 0` | 35 triples |
| no four on a circle | the 4×4 determinant with columns `x² + y²`, `x`, `y`, `1` is nonzero | 35 quadruples |

The integer facts are checked by the kernel with `decide` (no `native_decide`). The geometric
lemmas show that collinear points have zero cross product and that concyclic points have zero
circle determinant, because on a circle `x² + y²` is an affine combination of `x` and `y`.

## Files

- `Challenge.lean`: the statement, copied from Formal Conjectures (commit `2207c54d`).
- `Solution.lean`: the same statement, proved.
- `Heptagon/Defs.lean`: the definitions the statement uses.
- `Heptagon/Basic.lean`: the proof.
- `audit/Axioms.lean`: fails unless the result uses only `propext`, `Classical.choice` and `Quot.sound`.

## Build

```bash
lake exe cache get
lake build
lake env lean audit/Axioms.lean
```

## Related work

An earlier, independent Lean proof of the same statement, using a different seven-point set,
appears in an [Epoch AI benchmark run](https://github.com/epoch-research/LeanOpenProblems-results/blob/main/runs/erdos-ultima-alpha-1000usd-t4aijzkukl7718bm/Erdos213.erdos_213/Submission/CentralSeven.lean)
(September 2026). This repository checks the original Kreisel–Kurz heptagon.

## Authorship

Finn Doolan chose the problem, directed the work and reviewed it. The Lean code was drafted with
Claude Code (Claude Opus 5.5). Licensed under Apache 2.0.
