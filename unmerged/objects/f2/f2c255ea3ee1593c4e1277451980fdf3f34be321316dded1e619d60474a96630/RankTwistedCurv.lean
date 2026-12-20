import Q484.HeightFull.RankAnalyticCurv
import Q484.HeightFull.RankAnalyticTwist

namespace Q484.Height

/-- Positive exponential correction changes the logarithmic curvature from
minus the Weierstrass function to minus the original x-coordinate. -/
theorem rankTwistedCurv (c : ℂ) (σ ζ X₀ : ℂ → ℂ) (hs : Differentiable ℂ σ)
    (ds : ∀ z, σ z ≠ 0 → HasDerivAt σ (ζ z * σ z) z)
    (dz : ∀ z, σ z ≠ 0 → HasDerivAt ζ (-X₀ z) z)
    (z : ℂ) (hz : σ z ≠ 0) :
    let f := rankAnalyticTwist c σ
    deriv (deriv f) z * f z - (deriv f z)^2 = -(X₀ z - c) * (f z)^2 := by
  intro f
  have hne (w : ℂ) (h : f w ≠ 0) : σ w ≠ 0 := by
    intro hw
    exact h (by simp [f, rankAnalyticTwist, hw])
  refine rankSigmaCurv f (fun w => ζ w + c*w) (fun w => X₀ w - c)
    (rankAnalyticTwist_differentiable c σ hs) ?_ ?_ z ?_
  · intro w hw
    convert rankAnalyticTwist_hasDerivAt c σ hs w using 1
    rw [(ds w (hne w hw)).deriv]
    unfold f rankAnalyticTwist
    ring
  · intro w hw
    convert (dz w (hne w hw)).add ((hasDerivAt_id' w).const_mul c) using 1
    ring
  · exact mul_ne_zero hz (Complex.exp_ne_zero _)

#print axioms rankTwistedCurv
end Q484.Height
