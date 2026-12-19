import Q484.Curve.StollProductFormula

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))

theorem rr00PrincipalOne : stollPrincipal C hxC π irr 1 = 0 := by
  have h := stollPrincipal_mul C hxC π irr 1 1
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem rr00PrincipalInv (r : C.left.functionFieldˣ) :
    stollPrincipal C hxC π irr r⁻¹ = -stollPrincipal C hxC π irr r := by
  have h := stollPrincipal_mul C hxC π irr r r⁻¹
  rw [mul_inv_cancel, rr00PrincipalOne] at h
  exact add_left_cancel (h.symm.trans (add_neg_cancel _).symm)

noncomputable def rr00Pic :
    AddSubgroup (stollDegree (X := (fieldSource k ⟶ C))).ker where
  carrier := {d | ∃ r, stollPrincipal C hxC π irr r = d.val}
  zero_mem' := ⟨1, rr00PrincipalOne C hxC π irr⟩
  add_mem' := by
    rintro d e ⟨r, hr⟩ ⟨s, hs⟩
    refine ⟨r*s, ?_⟩
    exact (stollPrincipal_mul C hxC π irr r s).trans (congrArg₂ (· + ·) hr hs)
  neg_mem' := by
    rintro d ⟨r, hr⟩
    refine ⟨r⁻¹, ?_⟩
    exact (rr00PrincipalInv C hxC π irr r).trans (congrArg Neg.neg hr)

theorem rr00Pic_mem (d : (stollDegree (X := (fieldSource k ⟶ C))).ker) :
    d ∈ rr00Pic C hxC π irr ↔ ∃ r, stollPrincipal C hxC π irr r = d.val := Iff.rfl

#print axioms rr00Pic
end Q484.Curve
