import Q484.HeightFull.RankStandardPrimitiveChange
import Q484.Geometry.InverseCoordinates

namespace Q484.Height
open Filter Topology

theorem rankPrimitiveTransport {K : Type*} [NontriviallyNormedField K] [CharZero K]
    [CompleteSpace K] (a b c d e : K) (w L : K → K)
    (hw : AnalyticAt K w 0) (hw0 : w 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, w t = t^3 + a*t*w t + b*t^2*w t + c*(w t)^2 +
      d*t*(w t)^2 + e*(w t)^3)
    (hl : AnalyticAt K L 0) (hz : L 0 = 0)
    (hd : ∀ᶠ t in 𝓝 0, deriv L t * (1-a*t-b*t^2-2*c*w t-2*d*t*w t-3*e*(w t)^2) = 1) :
    ∃ log root : K → K, AnalyticAt K log 0 ∧ log 0 = 0 ∧ Tendsto root (𝓝 0) (𝓝 0) ∧
      (∀ᶠ t in 𝓝 0, root t = t^3 + (a^2+4*b)/4*t^2*root t + (a*c+2*d)/2*t*(root t)^2 +
        (c^2+4*e)/4*(root t)^3) ∧
      (∀ᶠ t in 𝓝 0, deriv log t * (1-(a^2+4*b)/4*t^2-2*((a*c+2*d)/2)*t*root t-
        3*((c^2+4*e)/4)*(root t)^2) = 1) ∧
      ∀ᶠ t in 𝓝 0, log (t/(1-(a*t+c*w t)/2)) = L t := by
  let D := fun t => 1-(a*t+c*w t)/2
  let F := fun t => t / D t
  let V := fun t => w t / D t
  have d0 : D 0 = 1 := by simp [D,hw0]
  have dn : D 0 ≠ 0 := by rw [d0]; exact one_ne_zero
  have da : AnalyticAt K D 0 := by unfold D; fun_prop (disch := norm_num)
  have af : AnalyticAt K F 0 := by unfold F; fun_prop (disch := assumption)
  have f0 : F 0 = 0 := zero_div _
  have df : HasDerivAt F 1 0 := by
    simpa [F,d0] using! (hasDerivAt_id' (0 : K)).div da.differentiableAt.hasDerivAt dn
  have sf : HasStrictFDerivAt F (ContinuousLinearMap.id K K) 0 := by
    have eF : fderiv K F 0 = ContinuousLinearMap.id K K := by
      rw [df.hasFDerivAt.fderiv]
      ext
      simp
    exact eF ▸ af.hasStrictFDerivAt
  obtain ⟨s,_,hs,fr,fl,hsa⟩ := Q484.Geometry.inverse_coordinates f0 sf
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs] using (hsa af).continuousAt.tendsto
  have tv : Tendsto V (𝓝 0) (𝓝 0) := by
    simpa only [hw0,zero_div] using! (hw.continuousAt.tendsto.div da.continuousAt.tendsto dn)
  have al : AnalyticAt K (L ∘ s) 0 := (show AnalyticAt K L (s 0) by rwa [hs]).comp (hsa af)
  have eq : ∀ᶠ t in 𝓝 0, (L ∘ s) (F t) = L t := fl.mono fun _ h => congrArg L h
  have changeLaw := rankStandardChange a b c d e w hw hw0 he
  refine ⟨L ∘ s,V ∘ s,al,by simp [hs,hz],tv.comp ts,?_,?_,eq⟩
  · filter_upwards [ts.eventually changeLaw,fr] with t ht h
    have hh := ht.1
    change V (s t) = F (s t)^3 + (a^2+4*b)/4*F (s t)^2*V (s t) +
      (a*c+2*d)/2*F (s t)*(V (s t))^2 + (c^2+4*e)/4*(V (s t))^3 at hh
    rw [h] at hh
    exact hh
  · filter_upwards [ts.eventually changeLaw,ts.eventually hd,fr,al.eventually_analyticAt,
      ts.eventually af.eventually_analyticAt,ts.eventually (eventually_eventually_nhds.mpr eq)]
      with t ht hx h hal haf heq
    have hcomp := ((show AnalyticAt K (L ∘ s) (F (s t)) by rwa [h]).differentiableAt.hasDerivAt.comp
      (s t) haf.differentiableAt.hasDerivAt)
    have he' : deriv L (s t) = deriv (L ∘ s) (F (s t)) * deriv F (s t) :=
      (hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).deriv
    have hh := ht.2
    change deriv F (s t) * _ = 1-(a^2+4*b)/4*F (s t)^2-2*((a*c+2*d)/2)*F (s t)*V (s t)-
        3*((c^2+4*e)/4)*(V (s t))^2 at hh
    rw [h] at hh he'
    rw [he',mul_assoc,hh] at hx
    exact hx

end Q484.Height
#print axioms Q484.Height.rankPrimitiveTransport

