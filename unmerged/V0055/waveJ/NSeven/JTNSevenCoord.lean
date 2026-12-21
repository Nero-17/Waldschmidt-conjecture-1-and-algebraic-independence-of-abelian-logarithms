import JSNSevenCoord
open Filter Topology
namespace Q484.AddGauss

variable {L V : Type*} [NontriviallyNormedField L]
  [NormedAddCommGroup V] [NormedSpace L V] [IsUltrametricDist V]

theorem n7_quad_steps (q : L) (hq : ‖q‖ ≤ 1) (a : ℕ → V) (z : V)
    (C : ℝ) (hC : 0 ≤ C)
    (step : ∀ n, ‖a (n + 1) - a n‖ ≤ C * ‖q‖ ^ n * ‖z‖ ^ 2) :
    ∀ n, ‖a n - a 0‖ ≤ C * ‖z‖ ^ 2 := by
  intro n
  induction n with
  | zero => simpa only [sub_self, norm_zero] using mul_nonneg hC (sq_nonneg ‖z‖)
  | succ n ih =>
    rw [← sub_add_sub_cancel (a (n + 1)) (a n) (a 0)]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le ((step n).trans ?_) ih
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC (pow_le_one₀ (norm_nonneg q) hq)) (sq_nonneg _)

theorem n7_scaled_step_deriv (q : L) (hq : ‖q‖ ≤ 1)
    (u : ℕ → V → V) (f : V → V) (C : ℝ) (hC : 0 ≤ C)
    (start : ∀ᶠ z in 𝓝 (0 : V), u 0 z = z)
    (lim : ∀ᶠ z in 𝓝 (0 : V), Tendsto (fun n : ℕ => (q ^ n)⁻¹ • u n z) atTop (𝓝 (f z)))
    (step : ∀ᶠ z in 𝓝 (0 : V), ∀ n : ℕ,
      ‖(q ^ (n + 1))⁻¹ • u (n + 1) z - (q ^ n)⁻¹ • u n z‖ ≤
        C * ‖q‖ ^ n * ‖z‖ ^ 2) :
    HasFDerivAt f (ContinuousLinearMap.id L V) 0 := by
  apply n7_scaled_limit_deriv q u f C lim
  filter_upwards [start, step] with z hz hs
  refine Eventually.of_forall fun n => ?_
  simpa only [pow_zero, inv_one, one_smul, hz] using
    n7_quad_steps q hq (fun k => (q ^ k)⁻¹ • u k z) z C hC hs n

end Q484.AddGauss
