import JXNSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jySectionsPoint {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (f : D.total.left ⟶ E.total.left) (h : W ≤ f ⁻¹ᵁ V)
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    (restriction : IsPullback (f.resLE V W h) W.ι V.ι f) :
    ∀ (U : E.total.left.Opens) (Z : D.total.left.Opens)
      (u : U ≤ V) (z : Z ≤ W) (e : Z ≤ f ⁻¹ᵁ U)
      {L : Type} [Field L] (p : Spec (CommRingCat.of L) ⟶ D.total.left)
      (hp : ⊤ ≤ p ⁻¹ᵁ Z) (s : Γ(E.total.left, V)),
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        (p.appLE Z ⊤ hp (D.total.left.presheaf.map (homOfLE z).op (f.appLE V W h s))) =
      (Scheme.ΓSpecIso (CommRingCat.of L)).hom
        (p.appLE Z ⊤ hp (f.appLE U Z e (E.total.left.presheaf.map (homOfLE u).op s))) := by
  intro U Z u z e L _ p hp s
  have paths := ((jxSectionsGen E D V W hv hw X gen f h base restriction).2 U Z u z e).1
  exact congrArg (fun t : Γ(E.total.left, V) ⟶ Γ(D.total.left, Z) =>
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom (p.appLE Z ⊤ hp (t s))) paths

#print axioms jySectionsPoint
end Q484.Main
