import JShiftBad
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Q484.Main
open Finset

theorem shift_proximity_of_product {I : Type} (u : Finset I) (hu : u.Nonempty)
    (distance proximity : I → ℝ) (cost : ℝ)
    (hn : ∀ i ∈ u, 0 ≤ distance i)
    (hupper : ∀ i ∈ u, distance i ≤ (2 : ℝ) ^ (-proximity i))
    (hlower : ((2 : ℝ) ^ (-cost)) ^ u.card ≤ ∏ i ∈ u, distance i) :
    ∃ i ∈ u, proximity i ≤ cost := by
  by_contra! h
  apply (not_lt_of_ge hlower)
  rw [← Finset.prod_const]
  have hlt : ∀ i ∈ u, distance i < (2 : ℝ) ^ (-cost) := fun i hi =>
    lt_of_le_of_lt (hupper i hi)
      (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg (h i hi)))
  classical
  obtain ⟨i, hi⟩ := hu
  rw [← Finset.mul_prod_erase u distance hi,
      ← Finset.mul_prod_erase u (fun _ => (2 : ℝ) ^ (-cost)) hi]
  have aux (s : Finset I) (hs : s ⊆ u) :
      (∏ j ∈ s, distance j) ≤ ∏ _j ∈ s, (2 : ℝ) ^ (-cost) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have hsub : s ⊆ u := (Finset.subset_insert j s).trans hs
      exact mul_le_mul_of_nonneg_left (ih hsub) (hn j (hs (Finset.mem_insert_self _ _)))
        |>.trans (mul_le_mul_of_nonneg_right (hlt j (hs (Finset.mem_insert_self _ _))).le
          (Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by norm_num) _)))
  exact (mul_le_mul_of_nonneg_left (aux (u.erase i) (Finset.erase_subset _ _))
    (hn i hi)).trans_lt (mul_lt_mul_of_pos_right (hlt i hi)
      (Finset.prod_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)))

/-- A normalized coordinate identity bounds one proximity even if some
of the defining sections vanish. The weights include the auxiliary norms. -/
theorem shift_proximity_of_coordinate {I J : Type} (u : Finset I) (terms : Finset J)
    (index : J → I) (hindex : ∀ j ∈ terms, index j ∈ u)
    (weight value : J → ℝ) (proximity : I → ℝ) (cost : ℝ)
    (hw : ∀ j ∈ terms, 0 ≤ weight j)
    (hvalue : ∀ j ∈ terms, value j ≤ weight j * (2 : ℝ) ^ (-proximity (index j)))
    (hid : 1 ≤ ∑ j ∈ terms, value j)
    (hcost : (∑ j ∈ terms, weight j) * (2 : ℝ) ^ (-cost) ≤ 1) :
    ∃ i ∈ u, proximity i ≤ cost := by
  by_contra! h
  obtain ⟨j,hj,hpos⟩ : ∃ j ∈ terms, 0 < value j := by
    by_contra! hz
    exact (not_le_of_gt (zero_lt_one.trans_le hid)) (Finset.sum_nonpos hz)
  have hwj : 0 < weight j := by
    refine lt_of_le_of_ne (hw j hj) ?_
    intro he
    have hh := hvalue j hj
    rw [← he, zero_mul] at hh
    exact (not_le_of_gt hpos) hh
  have hlt (i) (hi : i ∈ terms) :
      (2 : ℝ) ^ (-proximity (index i)) < (2 : ℝ) ^ (-cost) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg (h _ (hindex i hi)))
  rw [Finset.sum_mul] at hcost
  exact (not_lt_of_ge (hcost.trans hid)) (Finset.sum_lt_sum
    (fun i hi => (hvalue i hi).trans (mul_le_mul_of_nonneg_left
      (hlt i hi).le (hw i hi)))
    ⟨j,hj,(hvalue j hj).trans_lt (mul_lt_mul_of_pos_left (hlt j hj) hwj)⟩)

end Q484.Main
#print axioms Q484.Main.shift_proximity_of_coordinate
#print axioms Q484.Main.shift_proximity_of_product
