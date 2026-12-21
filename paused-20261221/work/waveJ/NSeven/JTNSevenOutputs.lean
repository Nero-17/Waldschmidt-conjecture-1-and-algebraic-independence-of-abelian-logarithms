import Mathlib
namespace Q484.AddGauss

theorem n7_scaled_step {L V G : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [AddCommGroup G]
    (p : ℕ) (q : L) (hq : q ≠ 0) (u : G → V) (x : G)
    (C : ℝ) (hC : 0 ≤ C)
    (decay : ∀ n : ℕ, ‖u (p ^ n • x)‖ ≤ ‖q‖ ^ n * ‖u x‖)
    (quad : ∀ n : ℕ, ‖u (p • (p ^ n • x)) - q • u (p ^ n • x)‖ ≤
      C * ‖u (p ^ n • x)‖ ^ 2) (n : ℕ) :
    ‖(q ^ (n+1))⁻¹ • u (p ^ (n+1) • x) - (q ^ n)⁻¹ • u (p ^ n • x)‖ ≤
      C / ‖q‖ * ‖q‖ ^ n * ‖u x‖ ^ 2 := by
  have h : (q ^ (n+1))⁻¹ * q = (q ^ n)⁻¹ := by
    rw [pow_succ]
    field_simp
  rw [pow_succ' p, mul_smul, ← h, mul_smul, ← smul_sub, norm_smul, norm_inv, norm_pow]
  have hp := norm_pos_iff.mpr hq
  apply (inv_mul_le_iff₀ (pow_pos hp (n+1))).2
  refine (quad n).trans ?_
  calc
    _ ≤ C * (‖q‖ ^ n * ‖u x‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (decay n) 2) hC
    _ = _ := by rw [pow_succ]; field_simp; ring

end Q484.AddGauss
