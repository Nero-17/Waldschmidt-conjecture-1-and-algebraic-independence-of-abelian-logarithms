import Q484.Rank.BostDimension
import Q484.Rank.ExtensionChart
namespace Q484.HeightFull
open Q484.Geometry Q484.Geometry.VectorExtension Q484.Rank
variable {K : Type} [Field K] {A : AbelianVariety K}

theorem vectorCubicBost (classification : BostDimension A)
    (dimension : Module.finrank K (lieSpace A.variety A.origin) = 1) :
    ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 := by
  obtain ⟨E,hu⟩ := exists_universal_of_classification classification.classification
  exact ⟨E,hu,(classification.degree E hu).trans dimension⟩

theorem vectorCubicExtOne
    (cl : ∀ E : VectorExtension A, (Fin 1 → K) →ₗ[K] E.kernelCoordinates)
    (realize : ∀ (n : ℕ) (c : (Fin 1 → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension A)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c)
    (arrowsClass : ∀ E F : VectorExtension A, Nonempty (arrows E F ≃ classMaps cl E F)) :
    ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 :=
  universal_of_realization cl realize arrowsClass

#print axioms vectorCubicBost
#print axioms vectorCubicExtOne
end Q484.HeightFull
