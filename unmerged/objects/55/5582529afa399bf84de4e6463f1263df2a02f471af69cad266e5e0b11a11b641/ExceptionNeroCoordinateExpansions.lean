import Q484.Crystal.ExceptionNeroGroundImage

namespace Q484.Crystal
open Module

variable {L K I : Type} [Field L] [Field K] [Algebra L K] [Fintype I]

theorem exceptionNeroCoordinateExpansions (ι : (I → L) →ₗ[L] (I → K))
    (hi : ∀ v i, ι v i = algebraMap L K (v i)) :
    exceptionNeroExpansions K ι := by
  classical
  intro x
  let S := Submodule.span L (Set.range x)
  letI : FiniteDimensional L S := FiniteDimensional.span_of_finite L (Set.finite_range x)
  let b := Module.finBasis L S
  let z (i : I) : S := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  refine ⟨finrank L S, fun j => S.subtype (b j), fun j i => b.repr (z i) j,
    b.linearIndependent.map' S.subtype (Submodule.ker_subtype S), ?_⟩
  funext i
  have eq := congrArg S.subtype (b.sum_repr (z i))
  rw [map_sum] at eq
  change _ = x i at eq
  rw [Finset.sum_apply]
  refine eq.symm.trans (Finset.sum_congr rfl ?_)
  intro j _
  rw [map_smul,Pi.smul_apply,hi,smul_eq_mul,Algebra.smul_def,mul_comm]

#print axioms exceptionNeroCoordinateExpansions
end Q484.Crystal
