import Q484.Geometry.BostRigidity
import Q484.Rank.BostDimension
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Geometry.VectorExtension Q484.Rank
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}

theorem vectorBostDimension
    (cl : ∀ E : VectorExtension A, (Fin (Module.finrank K (lieSpace A.variety A.origin)) → K) →ₗ[K] E.kernelCoordinates)
    (realize : ∀ (n : ℕ) (c : (Fin (Module.finrank K (lieSpace A.variety A.origin)) → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension A)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c)
    (compat : ∀ (E F : VectorExtension A) (f : arrows E F),
      (arrowKernel f).comp (cl E) = cl F)
    (lift : ∀ (E F : VectorExtension A) (u : E.kernelCoordinates →ₗ[K] F.kernelCoordinates),
      u.comp (cl E) = cl F → ∃ f : arrows E F, arrowKernel f = u)
    : BostDimension A := by
  refine ⟨cl,realize,?_⟩
  intro E F
  let a : arrows E F → classMaps cl E F := fun f => ⟨arrowKernel f, compat E F f⟩
  have bij : Function.Bijective a := by
    constructor
    · intro f g h
      exact arrowKernel_injective (rigidity E F) (congrArg Subtype.val h)
    · intro u
      obtain ⟨f,hf⟩ := lift E F u.val u.property
      exact ⟨f, Subtype.ext hf⟩
  refine ⟨Equiv.ofBijective a bij, ?_⟩
  intro f v
  letI : IsMonHom f.val := f.property.1
  exact (E.kernelLinearMap_spec F f.val f.property.2 v).symm

#print axioms vectorBostDimension
end Q484.HeightFull
