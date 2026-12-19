import Mathlib

namespace Q484.Height
noncomputable section

def rankAnalyticTwist (c : ℂ) (σ : ℂ → ℂ) (z : ℂ) :=
  σ z * Complex.exp (c * z ^ 2 / 2)

theorem rankAnalyticTwist_hasDerivAt (c : ℂ) (σ : ℂ → ℂ)
    (hs : Differentiable ℂ σ) (z : ℂ) :
    HasDerivAt (rankAnalyticTwist c σ)
      ((deriv σ z + c*z*σ z)*Complex.exp (c*z^2/2)) z := by
  have h : HasDerivAt (fun w : ℂ => c * w ^ 2 / 2) (c*z) z := by
    convert (((hasDerivAt_id' z).pow 2).const_mul c).div_const 2 using 1
    ring
  convert (hs z).hasDerivAt.mul h.cexp using 1 <;> first | rfl | ring

theorem rankAnalyticTwist_differentiable (c : ℂ) (σ : ℂ → ℂ)
    (hs : Differentiable ℂ σ) : Differentiable ℂ (rankAnalyticTwist c σ) :=
  fun z => (rankAnalyticTwist_hasDerivAt c σ hs z).differentiableAt

theorem rankAnalyticTwist_deriv (c : ℂ) (σ : ℂ → ℂ)
    (hs : Differentiable ℂ σ) (z : ℂ) :
    deriv (rankAnalyticTwist c σ) z =
      (deriv σ z + c*z*σ z)*Complex.exp (c*z^2/2) :=
  (rankAnalyticTwist_hasDerivAt c σ hs z).deriv

theorem rankAnalyticTwist_normalization (b₂ : ℤ) (σ : ℂ → ℂ)
    (hs : Differentiable ℂ σ) (ho : ∀ z, σ (-z) = -σ z)
    (hd : deriv σ 0 = 1) :
    let f := rankAnalyticTwist (((b₂ : ℚ)/12 : ℚ) : ℂ) σ
    (∀ z, f z = σ z * Complex.exp ((b₂ : ℂ)*z^2/24)) ∧
    (∀ z, f (-z) = -f z) ∧ deriv f 0 = 1 := by
  intro f
  refine ⟨fun z => ?_,fun z => ?_,?_⟩
  · unfold f rankAnalyticTwist
    push_cast
    congr 2
    ring
  · simp [f,rankAnalyticTwist,ho]
  · simp [f,rankAnalyticTwist_deriv _ _ hs,hd]

#print axioms rankAnalyticTwist_normalization
end
end Q484.Height
