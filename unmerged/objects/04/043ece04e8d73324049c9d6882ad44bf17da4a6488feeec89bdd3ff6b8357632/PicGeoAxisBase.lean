import Q484.HeightFull.PicGeoPull
import Q484.HeightFull.VectorOpenPoint

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K]

theorem picGeoAxisBase (C : AbelianVariety K) (U : C.variety.left.Opens)
    (h : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left (⊥ : PrimeSpectrum K) ∈ U) :
    ∃ b : Spec (.of K) ⟶ U.toScheme,
      b ≫ U.ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left := by
  let p : Spec (.of K) ⟶ C.variety.left :=
    (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left
  have hr : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    rw [show z = (⊥ : PrimeSpectrum K) from @Subsingleton.elim (PrimeSpectrum K) _ _ _]
    exact ⟨⟨_,h⟩,rfl⟩
  exact ⟨IsOpenImmersion.lift U.ι p hr,IsOpenImmersion.lift_fac _ _ _⟩

#print axioms picGeoAxisBase
end Q484.HeightFull
