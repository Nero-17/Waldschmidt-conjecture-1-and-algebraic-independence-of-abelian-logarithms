import Q484.HeightFull.HJetMatch
import Q484.HeightFull.ShortFrame

namespace Q484.HeightGrid
open Filter Topology PowerSeries
noncomputable section

variable {X Y ζ : ℂ → ℂ} {z g : ℂ}

theorem HJet.complex_local (t : ℂ)
    (hx : ∀ᶠ w in 𝓝 z, HasDerivAt X (Y w) w)
    (hy : ∀ᶠ w in 𝓝 z, HasDerivAt Y (6 * (X w * X w) - g / 2) w)
    (hz : ∀ᶠ w in 𝓝 z, HasDerivAt ζ (-X w) w) :
    HJet (fun n => iteratedDeriv n X z) (fun n => iteratedDeriv n Y z)
      (fun n => iteratedDeriv n (fun w => t - ζ w) z) g := by
  have ha : AnalyticAt ℂ X z := by
    obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp hx
    exact DifferentiableOn.analyticAt (fun w hw => (hU hw).differentiableAt.differentiableWithinAt)
      (ho.mem_nhds hzU)
  constructor
  · intro n
    rw [iteratedDeriv_succ']
    exact Filter.EventuallyEq.iteratedDeriv_eq n (hx.mono fun w hw => hw.deriv)
  · intro n
    have eq : deriv Y =ᶠ[𝓝 z] (fun w => 6 * (X * X) w) - (fun _ => g / 2) :=
      hy.mono fun w hw => hw.deriv
    have h : ContDiffAt ℂ n X z := ha.contDiffAt
    rw [iteratedDeriv_succ',eq.iteratedDeriv_eq n,
      iteratedDeriv_sub (contDiffAt_const.mul (h.mul h)) contDiffAt_const,
      iteratedDeriv_const,iteratedDeriv_const_mul _ (h.mul h),iteratedDeriv_mul h h]
    simp only [mul_assoc]
  · intro n
    have eq : deriv (fun w => t - ζ w) =ᶠ[𝓝 z] X := by
      filter_upwards [hz] with w hw
      simpa only [neg_neg] using (hw.const_sub t).deriv
    rw [iteratedDeriv_succ',eq.iteratedDeriv_eq n]

#print axioms HJet.complex_local
end
end Q484.HeightGrid
