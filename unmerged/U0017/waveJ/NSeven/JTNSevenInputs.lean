import JSNSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jtSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (f : D.total.left ⟶ E.total.left) (π : W.toScheme ⟶ V.toScheme)
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    (restriction : IsPullback π W.ι V.ι f)
    (sourceMap : V.ι ≫ E.total.hom =
      hv.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(E.total.left, V))))
    (targetMap : W.ι ≫ D.total.hom =
      hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap M Γ(D.total.left, W)))) :
    ∃ j : Γ(E.total.left, V) →+* Γ(D.total.left, W),
      π ≫ hv.isoSpec.hom = hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) ∧
      Function.Surjective (MvPolynomial.aeval (R := M) (fun a => j (X a))) := by
  apply jsSectionsGen E D V W hv hw X gen π
  rw [← targetMap, ← sourceMap]
  exact restriction.paste_vert base

#print axioms jtSectionsGen
end Q484.Main
