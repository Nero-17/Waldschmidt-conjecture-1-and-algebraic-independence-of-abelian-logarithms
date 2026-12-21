import JTNSevenInputs
import JTNSevenGen

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem juPreimageSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (f : D.total.left ⟶ E.total.left)
    (hv : IsAffineOpen V) (hw : IsAffineOpen (f ⁻¹ᵁ V))
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M))))
    
    (sourceMap : V.ι ≫ E.total.hom =
      hv.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(E.total.left, V))))
    (targetMap : (f ⁻¹ᵁ V).ι ≫ D.total.hom =
      hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap M Γ(D.total.left, (f ⁻¹ᵁ V))))) :
    ∃ j : Γ(E.total.left, V) →+* Γ(D.total.left, (f ⁻¹ᵁ V)),
      (f ∣_ V) ≫ hv.isoSpec.hom = hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) ∧
      Function.Surjective (MvPolynomial.aeval (R := M) (fun a => j (X a))) := by
  exact jtSectionsGen E D V (f ⁻¹ᵁ V) hv hw X gen f (f ∣_ V) base
    (jtPreimageSquare f V) sourceMap targetMap

#print axioms juPreimageSectionsGen
end Q484.Main
