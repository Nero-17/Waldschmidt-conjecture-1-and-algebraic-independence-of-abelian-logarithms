import JSCMDisk
open Filter Finset
namespace Q484.JointCrystal
variable {F : Type*} [NormedField F] [CompleteSpace F]
theorem cm_disk_nonvanishing (hu : ∀ x y : F, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ → F) (q : F) (C R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ n, ‖a n‖ ≤ C * R^n) (hr : R * ‖q‖ < 1)
    (hs : C * (R * ‖q‖) < ‖a 0‖) :
    (∑' j, a j * q^j) ≠ 0 := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 0)
  have bound (n : ℕ) :
      ‖(∑ j ∈ range (n+1), a j * q^j) - a 0‖ ≤ C * (R * ‖q‖) := by
    induction n with
    | zero => simpa using (show 0 ≤ C * (R * ‖q‖) by positivity)
    | succ n ih =>
      rw [sum_range_succ, add_sub_right_comm]
      refine (hu _ _).trans (max_le ih ?_)
      rw [norm_mul, norm_pow]
      refine (mul_le_mul_of_nonneg_right (ha (n+1)) (by positivity : 0 ≤ ‖q‖^(n+1))).trans ?_
      rw [mul_assoc, ← mul_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hr.le)) hC
  have lim := ((cm_disk_limit a q C R hR ha hr).comp (tendsto_add_atTop_nat 1)).sub_const (a 0)
  have h : ‖(∑' j, a j * q^j) - a 0‖ ≤ C * (R * ‖q‖) :=
    le_of_tendsto lim.norm (Eventually.of_forall bound)
  intro e
  rw [e, zero_sub, norm_neg] at h
  exact (not_le.mpr hs) h
end Q484.JointCrystal
