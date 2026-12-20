import Q484.Geometry.BostRigidity
import Q484.Rank.BostDimension
namespace Q484.HeightFull
open Q484.Geometry Q484.Geometry.VectorExtension Q484.Rank
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}

theorem vectorCubicPushout {d : ℕ}
    (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates)
    (realize : ∃ (E : VectorExtension A) (j : (Fin d → K) ≃ₗ[K] E.kernelCoordinates),
      cl E = j.toLinearMap)
    (compat : ∀ (E F : VectorExtension A) (f : arrows E F),
      (arrowKernel f).comp (cl E) = cl F)
    (lift : ∀ (E F : VectorExtension A) (u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates),
      u.comp (cl E) = cl F → ∃ f : arrows E F, arrowKernel f = u) :
    ∃ E : VectorExtension A, E.universal ∧ E.degree = d := by
  obtain ⟨E,j,hj⟩ := realize
  refine ⟨E,universal_of_unique_pushout E ?_,?_⟩
  · intro F
    obtain ⟨u,hu⟩ := unique_classMap_of_equiv cl E F j hj
    refine ⟨u.val,lift E F u.val u.property,?_⟩
    rintro v ⟨f,rfl⟩
    exact congrArg Subtype.val (hu ⟨arrowKernel f,compat E F f⟩)
  · simpa only [kernelCoordinates, Module.finrank_pi, Fintype.card_fin] using j.finrank_eq.symm

#print axioms vectorCubicPushout
end Q484.HeightFull
