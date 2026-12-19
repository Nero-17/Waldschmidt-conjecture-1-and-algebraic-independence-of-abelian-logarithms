import Q484.Crystal.ExceptionNeroSourceCoords
import Q484.Crystal.AffineChart
import Q484.Geometry.ClosedPoint

open CategoryTheory AlgebraicGeometry Q484.Geometry Polynomial
namespace Q484.Crystal

set_option backward.isDefEq.respectTransparency false in
theorem exceptionNeroSourcePair {L : Type} [Field L] [IsAlgClosed L]
    (D : Over (Spec (.of L))) (V : WeierstrassCurve.Affine L)
    (t : (fieldSource L ⟶ D) → V.Point)
    (f : D.left ⟶ Spec (CommRingCat.of V.CoordinateRing))
    (hf : ∀ p : fieldSource L ⟶ D,
      ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫
        (p.left ≫ f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom)
        (AdjoinRoot.of V.polynomial X) = affineCoords V (t p) false ∧
      ((Scheme.ΓSpecIso (CommRingCat.of V.CoordinateRing)).inv ≫
        (p.left ≫ f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom)
        (AdjoinRoot.root V.polynomial) = affineCoords V (t p) true) :
    ∃ S : Bool → Γ(D.left, ⊤), ∀ (p : fieldSource L ⟶ D) (b : Bool),
      (Scheme.ΓSpecIso (.of L)).hom (p.left.appTop (S b)) = affineCoords V (t p) b := by
  obtain ⟨x, y, h⟩ := exceptionNeroSourceCoords V f
  refine ⟨fun b => if b then y else x, fun p b => ?_⟩
  cases b
  · exact (h p.left).1.symm.trans (hf p).1
  · exact (h p.left).2.symm.trans (hf p).2

#print axioms exceptionNeroSourcePair
end Q484.Crystal
