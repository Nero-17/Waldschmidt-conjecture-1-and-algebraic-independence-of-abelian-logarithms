import Q484.HeightComplex.MarkedNegativeCoeff
namespace Q484.Height.FW
open Filter Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem laurentCircle_tendsto (P : Periods) (S : Finset ℂ) (L : ℂ → ℂ) (r B : ℝ)
    (h : Hyp P S L r B) (u : ℂ) (hu : u ∈ S) (z : ℂ) (_hz : away P S (4*r) z)
    (ht : TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N,
      poleTerm P u (n+1) z * (w-u)^(n+1)) (fun w => zeta P (z-w) - zeta P (z-u))
        atTop (Metric.sphere u r)) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, negativeCoeff L r u (n+1) * poleTerm P u (n+1) z)
      atTop (𝓝 (laurentCircle P L r u z - negativeCoeff L r u 0 * zeta P (z-u))) := by
  have ha : ∀ w ∈ Metric.sphere u r, away P S r w := by
    intro w hw v hv k
    have he : ‖w-u‖ = r := mem_sphere_iff_norm.mp hw
    by_cases hm : u ≠ v ∨ k ≠ 0
    · have lt := h.disjoint u hu v hv k hm
      have hle := norm_sub_le (w-v-period P k) (w-u)
      rw [show w-v-period P k-(w-u) = u-v-period P k by ring,he] at hle
      linarith
    push Not at hm
    obtain ⟨rfl,rfl⟩ := hm
    simp [period,he]
  have hc : ContinuousOn L (Metric.sphere u r) := by
    intro w hw
    apply (h.regular w ?_).continuousAt.continuousWithinAt
    intro v hv k he
    have hl := ha w hw v hv k
    rw [he,sub_self,norm_zero] at hl
    exact h.small.1.not_ge hl
  let F := fun (N : ℕ) (w : ℂ) => zeta P (z-u) * L w +
    ∑ n ∈ Finset.range N, poleTerm P u (n+1) z * (L w * (w-u)^(n+1))
  have cf : ∀ N, ContinuousOn (F N) (Metric.sphere u r) := by
    intro N
    unfold F
    exact (continuousOn_const.mul hc).add (continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul (hc.mul ((continuousOn_id.sub continuousOn_const).pow _)))
  have hf : TendstoUniformlyOn F (fun w => L w * zeta P (z-w)) atTop (Metric.sphere u r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    have hb : 0 < |B| + 1 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (div_pos hε hb)] with N hN
    intro w hw
    have hd := hN w hw
    rw [dist_eq_norm] at hd ⊢
    rw [show L w * zeta P (z-w) - F N w = L w * ((zeta P (z-w) - zeta P (z-u)) -
      ∑ n ∈ Finset.range N, poleTerm P u (n+1) z * (w-u)^(n+1)) by
        unfold F
        simp only [mul_sub,Finset.mul_sum,mul_left_comm (L w)]
        ring]
    rw [norm_mul,mul_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show ‖L w‖ ≤ |B| + 1 by linarith [h.bound w (ha w hw),le_abs_self B])
      (norm_nonneg _)) ((lt_div_iff₀ hb).mp hd)
  have t := hf.tendsto_circleIntegral_of_continuousOn h.small.1.le (Eventually.of_forall cf)
  refine ((t.const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).sub_const
    (negativeCoeff L r u 0 * zeta P (z-u))).congr' (Eventually.of_forall ?_)
  intro N
  change (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral (F N) u r -
    negativeCoeff L r u 0 * zeta P (z-u) =
    ∑ n ∈ Finset.range N, negativeCoeff L r u (n+1) * poleTerm P u (n+1) z
  induction N with
  | zero =>
    simp only [F,Finset.range_zero,Finset.sum_empty,add_zero,negativeCoeff,pow_zero,mul_one,
      circleIntegral.integral_const_mul,smul_eq_mul]
    ring
  | succ N ih =>
    rw [show F (N+1) = fun w => F N w + poleTerm P u (N+1) z * (L w * (w-u)^(N+1))
      by funext w; simp only [F,Finset.sum_range_succ,add_assoc]]
    have cm : ContinuousOn (fun w => poleTerm P u (N+1) z * (L w * (w-u)^(N+1)))
        (Metric.sphere u r) :=
      continuousOn_const.mul (hc.mul ((continuousOn_id.sub continuousOn_const).pow _))
    rw [circleIntegral.integral_add ((cf N).circleIntegrable h.small.1.le)
      (cm.circleIntegrable h.small.1.le),circleIntegral.integral_const_mul, Finset.sum_range_succ,
      ← ih]
    simp only [negativeCoeff,smul_eq_mul]
    ring
#print axioms laurentCircle_tendsto
end
end Q484.Height.FW
