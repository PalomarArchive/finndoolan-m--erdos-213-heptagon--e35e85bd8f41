/-
Copyright 2026 Finn Doolan.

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
public import Heptagon.Defs

/-!
# Erdős Problem 213: the Kreisel–Kurz heptagon

Seven points in the plane, no three on a line, no four on a circle, all 21 pairwise
distances integers (Kreisel–Kurz, Discrete Comput. Geom. 39 (2008), Figure 1).

Every point has the form `(X / 2227, Y / 2227 * √2002)` with `X Y : ℤ`. This turns all three
checks into integer arithmetic that the kernel can do with `decide`:

* distances: `(ΔX)² + 2002 (ΔY)² = (2227 d)²`,
* no three collinear: a 2×2 cross product, which is `√2002 / 2227²` times an integer,
* no four concyclic: a 4×4 "circle determinant", which is `√2002 / 2227⁴` times an integer.
-/

@[expose] public section

open EuclideanGeometry

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Erdos213.Heptagon

/- ### The data -/

/-- x-coordinates, times 2227. -/
def X : Fin 7 → ℤ := ![0, 22270 * 2227, 26127018, 245363 * 131, 17615968, 56068 * 131, 19079044]

/-- y-coordinates, divided by √2002 and times 2227. -/
def Y : Fin 7 → ℤ := ![0, 0, 932064, 3144 * 131, 238464, 3144 * 131, -54168]

/-- The distance matrix from the paper. -/
def D : Fin 7 → Fin 7 → ℕ := ![
  ![0, 22270, 22098, 16637, 9248, 8908, 8636],
  ![22270, 0, 21488, 11397, 15138, 20698, 13746],
  ![22098, 21488, 0, 10795, 14450, 13430, 20066],
  ![16637, 11397, 10795, 0, 7395, 11135, 11049],
  ![9248, 15138, 14450, 7395, 0, 5780, 5916],
  ![8908, 20698, 13430, 11135, 5780, 0, 10744],
  ![8636, 13746, 20066, 11049, 5916, 10744, 0]]

/- ### Integer facts, checked by the kernel -/

lemma int_dist (i j : Fin 7) :
    (X i - X j) ^ 2 + 2002 * (Y i - Y j) ^ 2 = (2227 * (D i j : ℤ)) ^ 2 := by
  revert i j; decide

lemma D_eq_zero (i j : Fin 7) : D i j = 0 → i = j := by
  revert i j; decide

/-- Twice the signed area of triangle `ijk` (with the √2002 and 2227 factors removed). -/
def cross (i j k : Fin 7) : ℤ := (X j - X i) * (Y k - Y i) - (X k - X i) * (Y j - Y i)

lemma cross_ne_zero (i j k : Fin 7) : i ≠ j → j ≠ k → i ≠ k → cross i j k ≠ 0 := by
  revert i j k; decide

/-- `x_a (y_b - y_c) - x_b (y_a - y_c) + x_c (y_a - y_b)`, a 3×3 determinant with a column
of ones. -/
def m3 {R : Type*} [CommRing R] (xa ya xb yb xc yc : R) : R :=
  xa * (yb - yc) - xb * (ya - yc) + xc * (ya - yb)

/-- The 4×4 determinant with columns `z, x, y, 1`, expanded along `z`. It vanishes whenever
`z` is an affine combination of `x` and `y`, i.e. when the points lie on a circle. -/
def circ {R : Type*} [CommRing R] (x y z : Fin 4 → R) : R :=
  z 0 * m3 (x 1) (y 1) (x 2) (y 2) (x 3) (y 3) - z 1 * m3 (x 0) (y 0) (x 2) (y 2) (x 3) (y 3)
  + z 2 * m3 (x 0) (y 0) (x 1) (y 1) (x 3) (y 3) - z 3 * m3 (x 0) (y 0) (x 1) (y 1) (x 2) (y 2)

/-- The circle determinant of four heptagon points, in integers. -/
def circInt (i j k l : Fin 7) : ℤ :=
  circ ![X i, X j, X k, X l] ![Y i, Y j, Y k, Y l]
    ![X i ^ 2 + 2002 * Y i ^ 2, X j ^ 2 + 2002 * Y j ^ 2,
      X k ^ 2 + 2002 * Y k ^ 2, X l ^ 2 + 2002 * Y l ^ 2]

lemma circInt_ne_zero (i j k l : Fin 7) :
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → circInt i j k l ≠ 0 := by
  revert i j k l; decide

/- ### Generic geometry lemmas -/

/-- If `z = a x + b y + k` on all four rows, the circle determinant is zero. -/
lemma circ_eq_zero {x y z : Fin 4 → ℝ} (a b k : ℝ) (h : ∀ m, z m = a * x m + b * y m + k) :
    circ x y z = 0 := by
  simp only [circ, m3, h]; ring

lemma cross_eq_zero_of_collinear {a b c : ℝ²} (h : Collinear ℝ {a, b, c}) :
    (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1) = 0 := by
  rw [collinear_iff_of_mem (p₀ := a) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨r, hr⟩ := hv b (by simp)
  obtain ⟨t, ht⟩ := hv c (by simp)
  rw [hr, ht]
  simp
  ring

/- ### The points -/

noncomputable section

/-- `√2002`, the characteristic of the heptagon. -/
def s : ℝ := Real.sqrt 2002

lemma s_sq : s ^ 2 = 2002 := Real.sq_sqrt (by norm_num)

lemma s_pos : 0 < s := Real.sqrt_pos.2 (by norm_num)

/-- The `i`-th point of the heptagon. -/
def pt (i : Fin 7) : ℝ² := !₂[(X i : ℝ) / 2227, (Y i : ℝ) / 2227 * s]

@[simp] lemma pt_zero (i : Fin 7) : pt i 0 = (X i : ℝ) / 2227 := by simp [pt]
@[simp] lemma pt_one (i : Fin 7) : pt i 1 = (Y i : ℝ) / 2227 * s := by simp [pt]

lemma dist_pt (i j : Fin 7) : dist (pt i) (pt j) = D i j := by
  have key : ((X i : ℝ) - X j) ^ 2 + 2002 * ((Y i : ℝ) - Y j) ^ 2 = (2227 * (D i j : ℝ)) ^ 2 := by
    exact_mod_cast int_dist i j
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one]
  simp only [Real.dist_eq, sq_abs]
  rw [show ((X i : ℝ) / 2227 - X j / 2227) ^ 2 + ((Y i : ℝ) / 2227 * s - Y j / 2227 * s) ^ 2
      = (D i j : ℝ) ^ 2 by
    linear_combination key / 2227 ^ 2 + ((Y i : ℝ) - Y j) ^ 2 / 2227 ^ 2 * s_sq]
  exact Real.sqrt_sq (by positivity)

lemma pt_injective : Function.Injective pt := by
  intro i j h
  apply D_eq_zero
  have h1 : (D i j : ℝ) = 0 := by rw [← dist_pt, h, dist_self]
  exact_mod_cast h1

/-- The heptagon. -/
def S : Set ℝ² := Set.range pt

lemma S_ncard : S.ncard = 7 := by
  rw [S, ← Set.image_univ, Set.ncard_image_of_injective _ pt_injective]
  simp

lemma not_collinear (i j k : Fin 7) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ {pt i, pt j, pt k} := by
  intro h
  have h0 := cross_eq_zero_of_collinear h
  simp only [pt_zero, pt_one] at h0
  have : (cross i j k : ℝ) * (s / 2227 ^ 2) = 0 := by
    simp only [cross]; push_cast; linear_combination h0
  rcases mul_eq_zero.1 this with h1 | h1
  · exact cross_ne_zero i j k hij hjk hik (by exact_mod_cast h1)
  · have : 0 < s / 2227 ^ 2 := by have := s_pos; positivity
    linarith

/-- A heptagon point at distance `r` from `c` satisfies the circle equation, written so that
the `z`-column is `x² + 2002 y²` (no `√2002` left in it). -/
lemma circle_eqn {m : Fin 7} {c : ℝ²} {r : ℝ} (h : dist (pt m) c = r) :
    ((X m : ℝ) / 2227) ^ 2 + 2002 * ((Y m : ℝ) / 2227) ^ 2
      = 2 * c 0 * ((X m : ℝ) / 2227) + 2 * c 1 * ((Y m : ℝ) / 2227 * s)
        + (r ^ 2 - c 0 ^ 2 - c 1 ^ 2) := by
  have h2 : dist (pt m) c ^ 2 = r ^ 2 := by rw [h]
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two,
    pt_zero, pt_one] at h2
  simp only [Real.dist_eq, sq_abs] at h2
  linear_combination h2 - ((Y m : ℝ) / 2227) ^ 2 * s_sq

lemma not_cospherical (i j k l : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ Cospherical ({pt i, pt j, pt k, pt l} : Set ℝ²) := by
  rintro ⟨c, r, hc⟩
  have h := circ_eq_zero (x := ![(X i : ℝ) / 2227, X j / 2227, X k / 2227, X l / 2227])
    (y := ![(Y i : ℝ) / 2227 * s, Y j / 2227 * s, Y k / 2227 * s, Y l / 2227 * s])
    (z := ![((X i : ℝ) / 2227) ^ 2 + 2002 * ((Y i : ℝ) / 2227) ^ 2,
      ((X j : ℝ) / 2227) ^ 2 + 2002 * ((Y j : ℝ) / 2227) ^ 2,
      ((X k : ℝ) / 2227) ^ 2 + 2002 * ((Y k : ℝ) / 2227) ^ 2,
      ((X l : ℝ) / 2227) ^ 2 + 2002 * ((Y l : ℝ) / 2227) ^ 2])
    (2 * c 0) (2 * c 1) (r ^ 2 - c 0 ^ 2 - c 1 ^ 2) (by
      intro m
      fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        exact circle_eqn (hc _ (by simp)))
  have h' : (circInt i j k l : ℝ) * (s / 2227 ^ 4) = 0 := by
    rw [← h]; simp only [circInt, circ, m3, Matrix.cons_val]; push_cast; ring
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact circInt_ne_zero i j k l hij hik hil hjk hjl hkl (by exact_mod_cast h1)
  · have : 0 < s / 2227 ^ 4 := by have := s_pos; positivity
    linarith

/-- No four points of `S` lie on a circle. -/
lemma S_noFourConcyclic (T : Set ℝ²) (hT : T ⊆ S) (hcard : T.ncard = 4) : ¬ Cospherical T := by
  have hfin : T.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨t, rfl⟩ : ∃ t : Finset ℝ², (t : Set ℝ²) = T := ⟨hfin.toFinset, by simp⟩
  rw [Set.ncard_coe_finset] at hcard
  obtain ⟨a, u, hau, rfl, hu⟩ := Finset.card_eq_succ.1 hcard
  obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.1 hu
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hau
  obtain ⟨hab, hac, had⟩ := hau
  simp only [Finset.coe_insert, Finset.coe_singleton] at hT ⊢
  obtain ⟨i, rfl⟩ := hT (Set.mem_insert _ _)
  obtain ⟨j, rfl⟩ := hT (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨k, rfl⟩ := hT (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  obtain ⟨l, rfl⟩ := hT (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  exact not_cospherical i j k l (by rintro rfl; exact hab rfl) (by rintro rfl; exact hac rfl)
    (by rintro rfl; exact had rfl) (by rintro rfl; exact hbc rfl) (by rintro rfl; exact hbd rfl)
    (by rintro rfl; exact hcd rfl)

/-- **Erdős Problem 213, seven points (Kreisel–Kurz 2008).** -/
theorem erdos213For_seven : Erdos213For 7 := by
  refine ⟨S, Set.finite_range _, S_ncard, ?_, fun Q ⟨hQ, hcard⟩ ↦ S_noFourConcyclic Q hQ hcard,
    ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
    exact not_collinear i j k (by rintro rfl; exact hij rfl) (by rintro rfl; exact hjk rfl)
      (by rintro rfl; exact hik rfl)
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact ⟨D i j, by rw [dist_pt]; simp⟩

end

end Erdos213.Heptagon
