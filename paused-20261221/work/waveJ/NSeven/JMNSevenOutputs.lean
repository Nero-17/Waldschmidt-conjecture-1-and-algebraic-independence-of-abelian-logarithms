import Mathlib
open Filter Topology
namespace Q484.AddGauss
theorem n7_scaled_error {K V : Type*} [NormedField K] [NormedAddCommGroup V] [NormedSpace K V]
    (q : K) (hq : q ≠ 0) (hsmall : ‖q‖ < 1) (C : ℝ) (u : ℕ → V)
    (quadratic : ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ C * (‖q‖ ^ n) ^ 2) :
    Tendsto (fun n : ℕ => (q ^ n)⁻¹ • u n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun n : ℕ => C * ‖q‖ ^ n) atTop (𝓝 0) by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hsmall).const_mul C)
  filter_upwards [quadratic] with n hn
  rw [norm_smul, norm_inv, norm_pow]
  have hp : 0 < ‖q‖ ^ n := pow_pos (norm_pos_iff.mpr hq) n
  exact (inv_mul_le_iff₀ hp).2 (by convert hn using 1 <;> ring)
end Q484.AddGauss
