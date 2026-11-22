/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# Erdős Problem 213: seven points in general position with integer distances

Formal Conjectures' statement `erdos_213.variants.KK08`, copied from
`FormalConjectures/ErdosProblems/213.lean` at commit
`2207c54d0dbe960de591d280f997b195bf3f6e28`, with its `category` and `AMS` attributes removed and
`Mathlib` imported in place of Formal Conjectures' library.

The statement uses two definitions from that library, `Set.Triplewise` and
`EuclideanGeometry.NonTrilinear` (from `FormalConjecturesForMathlib/Data/Set/Triplewise.lean` and
`FormalConjecturesForMathlib/Geometry/2d.lean` at the same commit). They are copied below with
their bodies unchanged. The notation `ℝ²` is written out as `EuclideanSpace ℝ (Fin 2)`.

*Reference:* [erdosproblems.com/213](https://www.erdosproblems.com/213)
-/

@[expose] public section

/--
The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`.
-/
protected def Set.Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

namespace EuclideanGeometry

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

end EuclideanGeometry

open EuclideanGeometry

namespace Erdos213

/--
The predicate (on $n$) that there exist $n$ points in $\mathbb{R}^2$,
no three on a line and no four on a circle,
such that all pairwise distances are integers.
-/
def Erdos213For (n : ℕ) : Prop := ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧ S.ncard = n ∧
    NonTrilinear S ∧
    (∀ Q : Set (EuclideanSpace ℝ (Fin 2)), Q ⊆ S ∧ Q.ncard = 4 →
      ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast)

/--
The best construction to date, due to Kreisel and Kurz, has $n = 7$.
-/
theorem erdos_213.variants.KK08 : Erdos213For 7 := by sorry

end Erdos213
