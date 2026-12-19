import Q484.Crystal.ExceptionNeroEquationSections

open CategoryTheory AlgebraicGeometry Polynomial

namespace Q484.Crystal

universe u

/-- The same morphism realizes the prescribed coordinates at every rational point. -/
theorem exceptionNeroSectionPoint {L : Type u} [Field L] [IsAlgClosed L]
    (A : Over (Spec (CommRingCat.of L))) [LocallyOfFiniteType A.hom]
    [AlgebraicGeometry.IsReduced A.left]
    (V : WeierstrassCurve.Affine L) (x y : Γ(A.left, ⊤))
    (h : ∀ p : Spec (CommRingCat.of L) ⟶ A.left, p ≫ A.hom = 𝟙 _ →
      V.Equation ((Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop x))
        ((Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop y))) :
    ∃ f : A ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L V.CoordinateRing))),
      ∀ p : Spec (CommRingCat.of L) ⟶ A.left,
        ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫
          (p ≫ f.left).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom)
          (AdjoinRoot.of V.polynomial X) =
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop x) ∧
        ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫
          (p ≫ f.left).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom)
          (AdjoinRoot.root V.polynomial) =
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop y) := by
  obtain ⟨f, hx, hy⟩ := exceptionNeroSectionMap A V x y
    (exceptionNeroEquationSections A V x y h)
  refine ⟨f, fun p => ?_⟩
  rw [Scheme.Hom.comp_appTop]
  constructor
  · exact congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop z)) hx
  · exact congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appTop z)) hy

#print axioms exceptionNeroSectionPoint

end Q484.Crystal
