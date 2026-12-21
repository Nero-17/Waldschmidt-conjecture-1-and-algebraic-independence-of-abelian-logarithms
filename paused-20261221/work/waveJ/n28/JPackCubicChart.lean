import Q484.TenBridge.Surface
import Q484.Unnumbered.CubicDXRankN6

namespace Q484.TenBridge
open Q484.Geometry Q484.Curve Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

def cubicOfTangentParameter (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (scalings : cubicScalings E c) (e : lieSpace E.variety E.origin ≃ₗ[ℚ] ℚ) :
    CubicPresentation where
  E := E
  c := c
  scalings := scalings
  coordinates := e.toLinearMap.prod (0 : lieSpace E.variety E.origin →ₗ[ℚ] ℚ)
  faithful := by
    intro x y h
    apply e.injective
    exact congrArg Prod.fst h
  chart := by
    intro a b
    have hs (x : ℚ) : (TrivSqZeroExt.inr x : DualNumber ℚ)^2 = 0 := by
      rw [pow_two]
      exact TrivSqZeroExt.inr_mul_inr (R := ℚ) x x
    rw [pow_succ _ 2, hs a, hs b, zero_mul, mul_zero, sub_zero]
    constructor
    · rintro ⟨x,hx⟩
      have hb : (0 : ℚ) = b := congrArg Prod.snd hx
      rw [← hb]
      rfl
    · intro h
      have hb : b = 0 := congrArg TrivSqZeroExt.snd h
      refine ⟨e.symm a,?_⟩
      change (e (e.symm a), (0 : ℚ)) = (a,b)
      rw [e.apply_symm_apply,hb]

theorem cubic_projective_input (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (scalings : cubicScalings E c) (e : lieSpace E.variety E.origin ≃ₗ[ℚ] ℚ) :
    ∃ P : CubicPresentation, P.E = E ∧
      Module.finrank ℚ (lieSpace P.E.variety P.E.origin) = 1 := by
  let P := cubicOfTangentParameter E c scalings e
  exact ⟨P,rfl,cubic_tangent_dimension P.E P.coordinates P.faithful P.chart⟩

end
end Q484.TenBridge
