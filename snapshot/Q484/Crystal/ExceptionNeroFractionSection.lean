import Q484.Crystal.ExceptionNeroSectionUnit

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Crystal

theorem exceptionNeroFractionSection {L : Type} [Field L] [IsAlgClosed L]
    (A : Over (Spec (.of L))) [LocallyOfFiniteType A.hom]
    (p q : Γ(A.left, ⊤))
    (h : ∀ y : fieldSource L ⟶ A,
      (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop q) ≠ 0) :
    ∃ f : Γ(A.left, ⊤), ∀ y : fieldSource L ⟶ A,
      (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop f) =
        (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop p) /
        (Scheme.ΓSpecIso (.of L)).hom (y.left.appTop q) := by
  obtain ⟨u, rfl⟩ := exceptionNeroSectionUnit A q h
  refine ⟨p * ↑(u⁻¹), fun y => ?_⟩
  apply (eq_div_iff (h y)).mpr
  let e := (y.left.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom
  change e (p * ↑(u⁻¹)) * e (↑u) = e p
  rw [← map_mul, mul_assoc, Units.inv_mul, mul_one]

#print axioms exceptionNeroFractionSection
end Q484.Crystal
