import JTNSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem juStructureMap {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (V : E.total.left.Opens) (hv : IsAffineOpen V) :
    V.ι ≫ E.total.hom =
      hv.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(E.total.left, V))) := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hv.isoSpec_hom_appTop]
  rw [← Category.assoc (Spec.map _).appTop, Scheme.ΓSpecIso_naturality]
  change _ = ((Scheme.ΓSpecIso (CommRingCat.of K)).hom ≫
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ E.total.hom.appTop ≫
      E.total.left.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op)) ≫ V.topIso.inv
  simp [Scheme.Hom.appTop, Scheme.Opens.ι_app]
  erw [Category.assoc, ← Functor.map_comp]
  rfl

theorem juSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    (hv : IsAffineOpen V) (hw : IsAffineOpen W)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (f : D.total.left ⟶ E.total.left) (π : W.toScheme ⟶ V.toScheme)
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    (restriction : IsPullback π W.ι V.ι f) :
    ∃ j : Γ(E.total.left, V) →+* Γ(D.total.left, W),
      π ≫ hv.isoSpec.hom = hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) ∧
      Function.Surjective (MvPolynomial.aeval (R := M) (fun a => j (X a))) :=
  jtSectionsGen E D V W hv hw X gen f π base restriction
    (juStructureMap E V hv) (juStructureMap D W hw)

#print axioms juSectionsGen
end Q484.Main
