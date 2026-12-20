import Mathlib
namespace Q484.Height.FW
open Filter Topology Metric
noncomputable section

def res (F : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun r => (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral F x r)

theorem res_eq_of_eventually (F : ℂ → ℂ) (x c : ℂ)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral F x r = c) :
    res F x = c := by
  unfold res
  apply Tendsto.limUnder_eq
  exact tendsto_const_nhds.congr' (h.mono fun _ he => he.symm)

theorem markedSimpleCircle (F : ℂ → ℂ) (x c : ℂ)
    (ha : ∀ᶠ t in 𝓝[≠] x, AnalyticAt ℂ F t)
    (ht : Tendsto (fun t => (t-x)*F t) (𝓝[≠] x) (𝓝 c)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral F x r = c := by
  classical
  let g := fun t : ℂ => if t = x then c else (t-x)*F t
  have gx : g x = c := if_pos rfl
  have gc : ContinuousAt g x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp ht ε hε)
    refine ⟨δ,hδ,?_⟩
    intro y hy
    by_cases h : y = x
    · simpa [h] using hε
    rw [gx,show g y = (y-x)*F y from if_neg h]
    exact hd ⟨hy,h⟩
  obtain ⟨R,hR,h⟩ := Metric.mem_nhdsWithin_iff.mp ha
  filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hR |>.filter_mono nhdsWithin_le_nhds] with r hr hrR
  have hr' : 0 < r := hr
  have hd (t : ℂ) (ht' : t ∈ closedBall x r) (hne : t ≠ x) : DifferentiableAt ℂ g t := by
    have hf : AnalyticAt ℂ F t := h ⟨closedBall_subset_ball hrR ht',hne⟩
    apply (((differentiableAt_id : DifferentiableAt ℂ id t).sub_const x).mul hf.differentiableAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hne] with y hy
    exact if_neg hy
  have hc : ContinuousOn g (closedBall x r) := by
    intro t ht'
    by_cases he : t = x
    · subst t
      exact gc.continuousWithinAt
    exact (hd t ht' he).continuousAt.continuousWithinAt
  have he := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (Set.countable_singleton x) (mem_ball_self hr') hc
    (fun t ht' => hd t (ball_subset_closedBall ht'.1) ht'.2)
  have eq : circleIntegral F x r = circleIntegral (fun t => g t / (t-x)) x r := by
    apply circleIntegral.integral_congr hr'.le
    intro t ht'
    have hn : t ≠ x := by
      intro et
      subst t
      exact hr'.ne (by simpa only [Metric.mem_sphere,dist_self] using ht')
    simp [g,hn,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]
  rw [eq,he,gx,smul_eq_mul,inv_mul_cancel_left₀]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

theorem markedSimpleResidue (F : ℂ → ℂ) (x c : ℂ)
    (ha : ∀ᶠ t in 𝓝[≠] x, AnalyticAt ℂ F t)
    (ht : Tendsto (fun t => (t-x)*F t) (𝓝[≠] x) (𝓝 c)) : res F x = c :=
  res_eq_of_eventually F x c (markedSimpleCircle F x c ha ht)

#print axioms markedSimpleResidue
end
end Q484.Height.FW




