import JPNSevenInputs
import JMNSevenInputs
import JMNSevenGen
import JKInputs
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Main
attribute [local instance] sectionAlgebra
theorem jqSectionsGen {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (V : E.total.left.Opens) (W : D.total.left.Opens)
    {σ : Type} (X : σ → Γ(E.total.left, V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (j : Γ(E.total.left, V) →+* Γ(D.total.left, W))
    (v : V.toScheme ≅ Spec (CommRingCat.of Γ(E.total.left, V)))
    (w : W.toScheme ≅ Spec (CommRingCat.of Γ(D.total.left, W)))
    (π : W.toScheme ⟶ V.toScheme)
    (compat : π ≫ v.hom = w.hom ≫ Spec.map (CommRingCat.ofHom j))
    (sq : IsPullback π
      (w.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap M Γ(D.total.left, W))))
      (v.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K Γ(E.total.left, V))))
      (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    (∀ a, MvPolynomial.aeval (R := M) (j ∘ X) (MvPolynomial.X a) = j (X a)) ∧
    Function.Surjective (MvPolynomial.aeval (R := M) (fun a => j (X a))) := by
  constructor
  · intro a
    simp
  apply jpSectionsGen E D V W X gen j
  exact sq.of_iso w v (Iso.refl _) (Iso.refl _)
    (by simpa using compat) (by simp) (by simp) (by simp)
end Q484.Main
