import JLShiftCoordinate

namespace Q484.Main
open Finset Real
noncomputable section

def shiftLogCost (x : ℝ) : ℝ := Real.log (max 1 x) / Real.log 2

theorem shiftLogCost_nonneg (x : ℝ) : 0 ≤ shiftLogCost x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_pos (by norm_num)).le

theorem shiftLogCost_pow (x : ℝ) : (2 : ℝ) ^ shiftLogCost x = max 1 x := by
  have h : Real.log 2 * shiftLogCost x = Real.log (max 1 x) := by
    have hn := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    unfold shiftLogCost
    field_simp
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), h,
    Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]

theorem shiftLogCost_room (x : ℝ) : x * (2 : ℝ) ^ (-shiftLogCost x) ≤ 1 := by
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), shiftLogCost_pow, ← div_eq_mul_inv]
  exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr (le_max_right _ _)

variable {J V : Type}

theorem shiftLogCost_term (s : Finset J) (a : J → ℝ) (j : J) (hj : j ∈ s) :
    a j ≤ (2 : ℝ) ^ (∑ i ∈ s, shiftLogCost (a i)) := by
  have h := Finset.single_le_sum (f := fun i => shiftLogCost (a i))
    (fun i _ => shiftLogCost_nonneg (a i)) hj
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h
  rw [shiftLogCost_pow] at hh
  exact (le_max_right 1 (a j)).trans hh

theorem shiftLogCost_sum (s : Finset J) (a : J → ℝ) :
    shiftLogCost (∑ j ∈ s, a j) ≤
      shiftLogCost s.card + ∑ j ∈ s, shiftLogCost (a j) := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp
  rw [shiftLogCost_pow, Real.rpow_add (by norm_num : (0 : ℝ) < 2), shiftLogCost_pow]
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
      (Real.one_le_rpow (by norm_num) (sum_nonneg fun j _ => shiftLogCost_nonneg (a j)))
  · calc
      _ ≤ ∑ _j ∈ s, (2 : ℝ) ^ (∑ i ∈ s, shiftLogCost (a i)) :=
        sum_le_sum fun j hj => shiftLogCost_term s a j hj
      _ = (s.card : ℝ) * _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem shiftLogCost_weighted [Fintype V] (s : Finset J) (a : V → J → ℝ)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∑ v, w v * shiftLogCost (∑ j ∈ s, a v j)) ≤
      (∑ v, w v) * shiftLogCost s.card + ∑ j ∈ s, ∑ v, w v * shiftLogCost (a v j) := by
  refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (shiftLogCost_sum s (a v)) (hw v)).trans_eq ?_
  simp only [mul_add, Finset.mul_sum, sum_add_distrib, Finset.sum_mul]
  exact congrArg (fun z : ℝ => (∑ v, w v * shiftLogCost s.card) + z) Finset.sum_comm

theorem shiftFiniteCost_weighted [Fintype V] (s : Finset J) (a : V → J → ℝ)
    (w : V → ℝ) :
    (∑ v, w v * (∑ j ∈ s, shiftLogCost (a v j))) =
      ∑ j ∈ s, ∑ v, w v * shiftLogCost (a v j) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end
end Q484.Main
