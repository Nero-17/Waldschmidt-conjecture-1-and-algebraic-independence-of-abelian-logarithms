import Q484.HeightFull.RankParameterDerivative
import Q484.HeightFull.RankAnalyticLogLaw
import Q484.HeightFull.RankStandardPrimitiveChange
import Q484.Height.BernardiSmallUnique

namespace Q484.Height
open Filter Topology Q484.Signed
set_option maxHeartbeats 2600000

theorem picIdealLongPrimitive {p : ℕ} [Fact p.Prime]
    (a b c d e : ℚ_[p]) (w : ℚ_[p] → ℚ_[p])
    (hw : AnalyticAt ℚ_[p] w 0) (hw0 : w 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, w t = t^3 + a*t*w t + b*t^2*w t + c*(w t)^2 +
      d*t*(w t)^2 + e*(w t)^3)
    {E : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]} (chart : SigmaFormalChart E P)
    (h₂ : E.a₂ = (a^2+4*b)/4) (h₄ : E.a₄ = (a*c+2*d)/2) (h₆ : E.a₆ = (c^2+4*e)/4) :
    ∃ L : ℚ_[p] → ℚ_[p], AnalyticAt ℚ_[p] L 0 ∧ L 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, deriv L t * (1-a*t-b*t^2-2*c*w t-2*d*t*w t-3*e*(w t)^2) = 1) ∧
      ∀ᶠ t in 𝓝 0, L t = bernardiInverseT p chart (t/(1-(a*t+c*w t)/2)) := by
  let D := fun t => 1-(a*t+c*w t)/2
  let F := fun t => t / D t
  let V := fun t => w t / D t
  have dn : D 0 ≠ 0 := by simp [D,hw0]
  have da : AnalyticAt ℚ_[p] D 0 := by unfold D; fun_prop (disch := norm_num)
  have af : AnalyticAt ℚ_[p] F 0 := by unfold F; fun_prop (disch := assumption)
  have f0 : F 0 = 0 := zero_div _
  have tf : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [f0] using af.continuousAt.tendsto
  have tv : Tendsto V (𝓝 0) (𝓝 0) := by
    simpa only [hw0,zero_div] using! (hw.continuousAt.tendsto.div da.continuousAt.tendsto dn)
  obtain ⟨_,_,_,s,sa,s0,sr,sl,_⟩ := chart.inverse p
  let A := bernardiAnalyticBuild chart
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [s0] using sa.continuousAt.tendsto
  have al : AnalyticAt ℚ_[p] (s ∘ F) 0 := (show AnalyticAt ℚ_[p] s (F 0) by rwa [f0]).comp af
  have law := rankStandardChange a b c d e w hw hw0 he
  rw [← h₂, ← h₄, ← h₆] at law
  have inv : ∀ᶠ x in 𝓝 0, A.t (s x) = x := sr
  refine ⟨s ∘ F,al,by simp [s0,f0],?_,tf.eventually (rankAnalyticLogUnique p chart s sl)⟩
  have t := ts.comp tf
  have un := bernardi_small_unique E.a₂ E.a₄ E.a₆ tf tv
    ((bernardiAnalyticBuild_w_tendsto chart).comp t)
  filter_upwards [un,law,t.eventually A.values,t.eventually (rankParameterDerivative chart),
    tf.eventually inv.eventually_nhds,tf.eventually sa.eventually_analyticAt,
    af.eventually_analyticAt] with x uniq hx hv hd hr hs hf
  have re : A.t (s (F x)) = F x := hr.self_of_nhds
  have ew := hv.2.2.1
  simp only [Function.comp_apply] at ew
  rw [re] at ew
  have ve : V x = A.w (s (F x)) := uniq hx.1 ew
  have derivInv := (hasDerivAt_id' (F x)).unique
    ((hd.comp (F x) hs.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm hr))
  change 1 = (1-E.a₂*(A.t (s (F x)))^2-2*E.a₄*A.t (s (F x))*A.w (s (F x))-
    3*E.a₆*(A.w (s (F x)))^2) * deriv s (F x) at derivInv
  rw [re, ← ve] at derivInv
  rw [(hs.differentiableAt.hasDerivAt.comp x hf.differentiableAt.hasDerivAt).deriv,
    mul_assoc, hx.2, mul_comm]
  exact derivInv.symm

#print axioms picIdealLongPrimitive
end Q484.Height

