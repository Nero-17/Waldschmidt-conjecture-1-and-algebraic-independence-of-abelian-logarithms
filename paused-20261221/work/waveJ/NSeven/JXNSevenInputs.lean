import JWNSevenInputs

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jxSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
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
    Function.Surjective (MvPolynomial.aeval (R := M) (fun a => f.appLE V W h (X a))) ∧
    ∀ (U : E.total.left.Opens) (Z : D.total.left.Opens)
      (u : U ≤ V) (z : Z ≤ W) (e : Z ≤ f ⁻¹ᵁ U) ,
      f.appLE V W h ≫ D.total.left.presheaf.map (homOfLE z).op =
        E.total.left.presheaf.map (homOfLE u).op ≫ f.appLE U Z e ∧
      ∀ P : MvPolynomial σ K,
        D.total.left.presheaf.map (homOfLE z).op (f.appLE V W h (MvPolynomial.aeval X P)) =
          f.appLE U Z e (E.total.left.presheaf.map (homOfLE u).op (MvPolynomial.aeval X P)) := by
  refine ⟨(jwSectionsGen E D V W hv hw X gen f h base restriction).1, ?_⟩
  intro U Z u z e
  have paths : f.appLE V W h ≫ D.total.left.presheaf.map (homOfLE z).op =
      E.total.left.presheaf.map (homOfLE u).op ≫ f.appLE U Z e := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  refine ⟨paths, fun P => ?_⟩
  exact congrArg (fun t : Γ(E.total.left, V) ⟶ Γ(D.total.left, Z) =>
    t (MvPolynomial.aeval X P)) paths

#print axioms jxSectionsGen
end Q484.Main
