import Q484.Curve.StollProductFormula

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace Module
noncomputable section
set_option maxHeartbeats 1200000

variable {k : Type} [Field k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

theorem stollSections_add_principal_finrank (D : Pts →₀ ℤ) (r : Fˣ) :
    finrank k (stollSections C π irr (D + stollPrincipal C hxC π irr r)) =
      finrank k (stollSections C π irr D) := by
  let f : F →ₗ[k] F := LinearMap.mul k F r.val
  have hi : Function.Injective f := mul_right_injective₀ r.ne_zero
  have mem (a : F) : a ∈ stollSections C π irr (D + stollPrincipal C hxC π irr r) ↔
      f a ∈ stollSections C π irr D := by
    by_cases h : a = 0
    · simp [h]
    let u := Units.mk0 a h
    change u.val ∈ _ ↔ (r*u).val ∈ _
    rw [stollSections_mem C hxC,stollSections_mem C hxC,stollPrincipal_mul]
    simp only [Finsupp.add_apply, add_assoc]
  have eq : (stollSections C π irr (D + stollPrincipal C hxC π irr r)).map f =
      stollSections C π irr D := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (mem a).mp ha
    · intro hy
      have h : f (r.val⁻¹*y) = y := by
        change r.val * (r.val⁻¹*y) = y
        rw [mul_inv_cancel_left₀ r.ne_zero]
      exact ⟨_,(mem _).mpr (by rw [h]; exact hy),h⟩
  rw [← eq]
  exact (Submodule.equivMapOfInjective f hi _).finrank_eq

#print axioms stollSections_add_principal_finrank
end
end Q484.Curve
