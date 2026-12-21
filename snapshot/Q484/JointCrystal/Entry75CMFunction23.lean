import Mathlib

namespace Q484.JointCrystal
open WeierstrassCurve.Affine

theorem entry75CMNonsing23 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (u : ℂ) (hu : u^2 + u + 1 = 0)
    (x y : ℂ) (h : W.toAffine.Nonsingular x y) :
    W.toAffine.Nonsingular (u*x) y := by
  have cube : u^3 = 1 := by linear_combination (u-1)*hu
  have eq := W.toAffine.equation_iff_nonsingular.mpr h
  apply W.toAffine.equation_iff_nonsingular.mp
  rw [equation_iff] at eq ⊢
  simpa only [WeierstrassCurve.toAffine,h₁,h₂,h₄,mul_pow,cube,one_mul,zero_mul] using eq

noncomputable def entry75CMFunction23 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (u : ℂ) (hu : u^2 + u + 1 = 0) : W.toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some (u*x) y (entry75CMNonsing23 W h₁ h₂ h₄ u hu x y h)

theorem entry75CMFunctionAct23 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₄ : W.a₄ = 0)
    (u : ℂ) (hu : u^2 + u + 1 = 0)
    (x y : ℂ) (h : W.toAffine.Nonsingular x y) :
    ∃ h', entry75CMFunction23 W h₁ h₂ h₄ u hu (.some x y h) = .some (u*x) y h' :=
  ⟨entry75CMNonsing23 W h₁ h₂ h₄ u hu x y h,rfl⟩

#print axioms entry75CMNonsing23
#print axioms entry75CMFunctionAct23
end Q484.JointCrystal
