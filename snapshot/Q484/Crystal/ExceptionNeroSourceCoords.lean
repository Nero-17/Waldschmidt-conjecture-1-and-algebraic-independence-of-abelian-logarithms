import Mathlib

open CategoryTheory AlgebraicGeometry Polynomial

namespace Q484.Crystal

universe u

/-- Pull back both affine coordinates along the given arrow, on any source scheme. -/
theorem exceptionNeroSourceCoords {L : Type u} [Field L]
    {D : Scheme.{u}} (V : WeierstrassCurve.Affine L)
    (f : D ⟶ Spec (CommRingCat.of V.CoordinateRing)) :
    ∃ x y : Γ(D, ⊤), ∀ p : Spec (CommRingCat.of L) ⟶ D,
      ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫
        (p ≫ f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom)
        (AdjoinRoot.of V.polynomial X) =
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop x) ∧
      ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫
        (p ≫ f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom)
        (AdjoinRoot.root V.polynomial) =
        (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop y) := by
  refine ⟨f.appTop ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv
      (AdjoinRoot.of V.polynomial X)),
    f.appTop ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv
      (AdjoinRoot.root V.polynomial)), fun p => ?_⟩
  rw [Scheme.Hom.comp_appTop]
  exact ⟨rfl, rfl⟩

#print axioms exceptionNeroSourceCoords

end Q484.Crystal
