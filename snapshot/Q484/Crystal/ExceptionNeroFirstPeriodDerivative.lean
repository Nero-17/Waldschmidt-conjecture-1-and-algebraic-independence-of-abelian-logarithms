import Mathlib

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology

theorem firstPeriodDerivative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) (A : E →L[ℂ] F)
    (hd : HasFDerivAt f A 0)
    (double : ∀ᶠ x in 𝓝 (0 : E), f (x + x) = f x + f x) :
    ∀ᶠ x in 𝓝 (0 : E), f x = A x := by
  have h0 : f 0 = 0 := by
    have h := double.self_of_nhds
    rw [zero_add] at h
    exact add_left_cancel ((add_zero (f 0)).trans h).symm
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp double
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  let q : ℂ := 2⁻¹
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hn (n : ℕ) : q^n ≠ 0 := pow_ne_zero _ (by norm_num [q])
  have ht : Tendsto (fun n : ℕ => q^n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq,
      Eventually.of_forall hn⟩
  have ident (n : ℕ) : f (q^n • x) = q^n • f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hb : q^(n+1) • x ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) hq.le)) hx
      have eq := hball hb
      have sum : q^(n+1) + q^(n+1) = q^n := by
        rw [pow_succ]
        unfold q
        ring
      change f (q^(n+1) • x + q^(n+1) • x) = _ at eq
      rw [← add_smul, sum, ih] at eq
      apply (smul_right_injective F (by norm_num : (2 : ℂ) ≠ 0))
      change (2 : ℂ) • f (q^(n+1) • x) = (2 : ℂ) • (q^(n+1) • f x)
      rw [two_smul ℂ, two_smul ℂ, ← eq, ← add_smul, sum]
  have line : HasDerivAt (fun t : ℂ => t • x) x 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).smul_const x
  have hd' : HasFDerivAt f A ((0 : ℂ) • x) := by simpa using hd
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp
    (hd'.comp_hasDerivAt (0 : ℂ) line)).comp ht
  have fixed : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (A x)) := by
    apply lim.congr'
    filter_upwards with n
    simp only [Function.comp_apply, zero_add, zero_smul, h0, sub_zero, ident,
      inv_smul_smul₀ (hn n)]
  exact tendsto_nhds_unique tendsto_const_nhds fixed

#print axioms firstPeriodDerivative
end Q484.Crystal.NeroFirstCopy
