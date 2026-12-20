import Q484.HeightFull.ActualAffineCoordinateTest
open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
theorem inverseUUVDense {K : Type} [Field K] [Algebra K ℂ]
    {X A : Over (Spec (.of K))} (π : X ⟶ A) [Smooth π.left] [LocallyOfFiniteType X.hom]
    (U : A.left.Opens) (hd : Dense (U : Set A.left))
    (n : X ⟶ X) (B : (X ⊗ X).left.Opens)
    (ok : ∀ x : Over.mk (fieldSpecMap K ℂ) ⟶ X, (x ≫ π).left (⊥ : PrimeSpectrum ℂ) ∈ U →
      (lift x (x ≫ n)).left (⊥ : PrimeSpectrum ℂ) ∈ B) :
    Dense (((lift (𝟙 X) n).left ⁻¹ᵁ B : X.left.Opens) : Set X.left) := by
  have test := complexTestSmooth π (fun x => (lift x (x ≫ n)).left (⊥ : PrimeSpectrum ℂ) ∈ B) U hd ok
  apply Dense.mono _ test
  rintro _ ⟨⟨x,hx⟩,rfl⟩
  have eq : x ≫ lift (𝟙 X) n = lift x (x ≫ n) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  change (x ≫ lift (𝟙 X) n).left (⊥ : PrimeSpectrum ℂ) ∈ B
  rw [eq]
  exact hx
#print axioms inverseUUVDense
end Q484.HeightFull.ActualVectorAtlas
