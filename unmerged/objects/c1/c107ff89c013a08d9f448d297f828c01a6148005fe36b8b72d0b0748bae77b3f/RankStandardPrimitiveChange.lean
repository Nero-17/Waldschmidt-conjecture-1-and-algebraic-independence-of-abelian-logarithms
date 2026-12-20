import Q484.Height.BernardiProjectiveT

namespace Q484.Height
open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

private theorem rankEulerLong (a b c d e t w v : K)
    (he : w = t^3 + a*t*w + b*t^2*w + c*w^2 + d*t*w^2 + e*w^3)
    (hd : v = 3*t^2 + a*(w+t*v) + b*(2*t*w+t^2*v) + c*(2*w*v) +
      d*(w^2+t*(2*w*v)) + e*(3*w^2*v)) :
    (t*v-w)*(1-a*t-b*t^2-2*c*w-2*d*t*w-3*e*w^2) = 2*w*(1-(a*t+c*w)/2) := by
  linear_combination t*hd - 3*he

theorem rankStandardChange [CompleteSpace K] (a b c d e : K) (w : K → K)
    (hw : AnalyticAt K w 0) (hw0 : w 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, w t = t^3 + a*t*w t + b*t^2*w t + c*(w t)^2 +
      d*t*(w t)^2 + e*(w t)^3) :
    let D := fun t => 1-(a*t+c*w t)/2
    let F := fun t => t / D t
    let V := fun t => w t / D t
    ∀ᶠ t in 𝓝 0,
      V t = (F t)^3 + (a^2+4*b)/4*(F t)^2*V t + (a*c+2*d)/2*F t*(V t)^2 +
        (c^2+4*e)/4*(V t)^3 ∧
      deriv F t * (1-a*t-b*t^2-2*c*w t-2*d*t*w t-3*e*(w t)^2) =
        1-(a^2+4*b)/4*(F t)^2-2*((a*c+2*d)/2)*F t*V t-3*((c^2+4*e)/4)*(V t)^2 := by
  intro D F V
  have da : AnalyticAt K D 0 := by unfold D; fun_prop (disch := norm_num)
  have dn : D 0 ≠ 0 := by simp [D,hw0]
  filter_upwards [hw.eventually_analyticAt, eventually_eventually_nhds.mpr he,
    da.continuousAt.eventually_ne dn] with t ht h hn
  have hv := ht.differentiableAt.hasDerivAt
  have hi := hasDerivAt_id' t
  have heq := h.self_of_nhds
  have hd : deriv w t = 3*t^2 + a*(w t+t*deriv w t) +
      b*(2*t*w t+t^2*deriv w t) + c*(2*w t*deriv w t) +
      d*((w t)^2+t*(2*w t*deriv w t)) + e*(3*(w t)^2*deriv w t) := by
    have hr := (((((hi.pow 3).add (((hi.const_mul a).mul hv))).add
      ((((hi.pow 2).const_mul b).mul hv))).add ((hv.pow 2).const_mul c)).add
      ((hi.const_mul d).mul (hv.pow 2))).add ((hv.pow 3).const_mul e)
    have h' := hv.unique (hr.congr_of_eventuallyEq h)
    refine h'.trans ?_
    norm_num
    ring
  have eu := rankEulerLong a b c d e t (w t) (deriv w t) heq hd
  have hf : HasDerivAt F ((1*D t-t*(0-(a*1+c*deriv w t)/2))/(D t)^2) t :=
    hi.div ((hasDerivAt_const t (1 : K)).sub
      (((hi.const_mul a).add (hv.const_mul c)).div_const 2)) hn
  constructor
  · unfold F V
    linear_combination (norm := (field_simp; unfold D; ring)) (1/(D t)^3)*heq
  · rw [hf.deriv]
    unfold F V
    linear_combination (norm := (field_simp; unfold D; ring)) (c/(2*(D t)^2))*eu

end Q484.Height
#print axioms Q484.Height.rankStandardChange
