import JXNSevenRadius
import JWNSevenCoord

open Filter Topology Q484.Main
namespace Q484.AddGauss
variable {L V : Type*} [NontriviallyNormedField L] [NormedAddCommGroup V]
    [NormedSpace L V] [IsUltrametricDist V]
    {f : V → V} {q : L} {C r : ℝ}

theorem n7_pair_iterate_strict (hC : 0 ≤ C) (hr : C * r < ‖q‖)
    (hr0 : 0 < r) (hq : ‖q‖ < 1) (h0 : f 0 = 0)
    (hf : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(f x - q • x) - (f y - q • y)‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖)
    (g : V → V) (lim : ∀ᶠ x in 𝓝 (0 : V),
      Tendsto (fun n : ℕ => (q ^ n)⁻¹ • f^[n] x) atTop (𝓝 (g x))) :
    HasStrictFDerivAt g (ContinuousLinearMap.id L V) 0 := by
  have hp := (mul_nonneg hC hr0.le).trans_lt hr
  have hn := norm_pos_iff.mp hp
  have hquad (z : V) (hz : ‖z‖ ≤ r) : ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2 := by
    simpa [h0, max_eq_left (norm_nonneg z), sq, mul_assoc] using
      hf z 0 hz (by simpa using hr0.le)
  have near : ∀ᶠ x in 𝓝 (0 : V), ‖x‖ ≤ r := by
    filter_upwards [Metric.ball_mem_nhds (0 : V) hr0] with x hx
    exact (show ‖x‖ < r by simpa only [Metric.mem_ball, dist_zero_right] using hx).le
  refine n7_normalized_pair_strict_deriv q (fun n => f^[n]) g (C / ‖q‖)
    (Eventually.of_forall fun _ => rfl) lim ?_
  filter_upwards [(continuous_fst.tendsto ((0 : V), (0 : V))).eventually near,
    (continuous_snd.tendsto ((0 : V), (0 : V))).eventually near] with p hx hy
  intro n
  have shrink (z : V) (hz : ‖z‖ ≤ r) : ‖f^[n] z‖ ≤ ‖z‖ :=
    (jtNSeven_iterate_bound hC hr hq hquad hz n).1.trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le))
  have bx := shrink p.1 hx
  have by' := shrink p.2 hy
  have cancel : (q ^ (n+1))⁻¹ * q = (q ^ n)⁻¹ := by
    rw [pow_succ, mul_inv_rev, mul_right_comm, inv_mul_cancel₀ hn, one_mul]
  calc
    _ = ‖(q ^ (n+1))⁻¹ • ((f (f^[n] p.1) - q • f^[n] p.1) -
        (f (f^[n] p.2) - q • f^[n] p.2))‖ := by
      simp only [Function.iterate_succ_apply', smul_sub, smul_smul, cancel]
      congr 1
      abel
    _ ≤ (‖q‖ ^ (n+1))⁻¹ * (C * max ‖p.1‖ ‖p.2‖ * (‖q‖ ^ n * ‖p.1 - p.2‖)) := by
      rw [norm_smul, norm_inv, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (hf _ _ (bx.trans hx) (by'.trans hy)).trans ?_
      rw [jxNSeven_iterate_scale hC hr hq h0 hf hx hy n]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (max_le_max bx by') hC) (by positivity)
    _ = _ := by
      rw [pow_succ]
      field_simp
      <;> ring

end Q484.AddGauss
