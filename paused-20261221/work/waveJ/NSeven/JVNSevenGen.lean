import JUNSevenGen

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jvIntersectionSquare {X Y : Scheme} (f : X ⟶ Y) (U V : Y.Opens) :
    f ⁻¹ᵁ (U ⊓ V) = (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) ∧
    IsPullback (f ∣_ (U ⊓ V)) (f ⁻¹ᵁ (U ⊓ V)).ι (U ⊓ V).ι f :=
  ⟨by ext x; rfl, jtPreimageSquare f (U ⊓ V)⟩

theorem jvIntersectionSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (U V : E.total.left.Opens) (f : D.total.left ⟶ E.total.left)
    (hv : IsAffineOpen (U ⊓ V))
    (hw : IsAffineOpen ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)))
    {σ : Type} (X : σ → Γ(E.total.left, U ⊓ V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    (sourceMap : (U ⊓ V).ι ≫ E.total.hom =
      hv.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(E.total.left, U ⊓ V))))
    (targetMap : ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)).ι ≫ D.total.hom =
      hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap M Γ(D.total.left, (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V))))) :
    ∃ j : Γ(E.total.left, U ⊓ V) →+* Γ(D.total.left, (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)),
      (f ∣_ (U ⊓ V)) ≫ hv.isoSpec.hom =
        hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) ∧
      Function.Surjective (MvPolynomial.aeval (R := M) (fun a => j (X a))) := by
  exact jtSectionsGen E D (U ⊓ V) ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)) hv hw X gen f
    (f ∣_ (U ⊓ V)) base (jvIntersectionSquare f U V).2 sourceMap targetMap

#print axioms jvIntersectionSectionsGen
end Q484.Main
