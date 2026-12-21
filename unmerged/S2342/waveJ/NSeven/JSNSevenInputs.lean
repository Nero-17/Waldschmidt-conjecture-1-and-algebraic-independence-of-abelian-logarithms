import JQNSevenInputs
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Opposite
open scoped CategoryTheory.MonObj
namespace Q484.Main
attribute [local instance] sectionAlgebra
theorem jsSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (π : W.toScheme ⟶ V.toScheme)
    (sq : IsPullback π
      (hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap M Γ(D.total.left, W))))
      (hv.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(E.total.left, V))))
      (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    ∃ j : Γ(E.total.left, V) →+* Γ(D.total.left, W),
      π ≫ hv.isoSpec.hom = hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) ∧
      Function.Surjective (MvPolynomial.aeval (R := M) (fun a => j (X a))) := by
  let p := hw.isoSpec.inv ≫ π ≫ hv.isoSpec.hom
  let j := (Scheme.Spec.preimage p).unop.hom
  have hp : Spec.map (CommRingCat.ofHom j) = p := Scheme.Spec.map_preimage p
  have compat : π ≫ hv.isoSpec.hom = hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) := by
    rw [hp]
    simp [p]
  exact ⟨j, compat, (jqSectionsGen E D V W X gen j hv.isoSpec hw.isoSpec π compat sq).2⟩
end Q484.Main
