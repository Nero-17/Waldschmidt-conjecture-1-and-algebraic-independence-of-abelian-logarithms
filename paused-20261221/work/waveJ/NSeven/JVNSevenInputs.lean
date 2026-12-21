import JUNSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jvSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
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
    Function.Surjective (MvPolynomial.aeval (R := M) (fun a => f.appLE V W h (X a))) := by
  obtain ⟨j, hj, hgen⟩ := juSectionsGen E D V W hv hw X gen f (f.resLE V W h)
    base restriction
  have heq : CommRingCat.ofHom j = f.appLE V W h := by
    apply Quiver.Hom.op_inj
    apply Scheme.Spec.map_injective
    apply (cancel_epi hw.isoSpec.hom).mp
    change hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) =
      hw.isoSpec.hom ≫ Spec.map (f.appLE V W h)
    rw [← hj, hv.isoSpec_hom, hw.isoSpec_hom]
    exact (Scheme.Opens.toSpecΓ_SpecMap_appLE f V W h).symm
  have hfamily : (fun a => j (X a)) = (fun a => f.appLE V W h (X a)) :=
    funext fun a => congrArg (fun t : Γ(E.total.left, V) ⟶ Γ(D.total.left, W) => t (X a)) heq
  rw [hfamily] at hgen
  exact hgen

#print axioms jvSectionsGen
end Q484.Main
