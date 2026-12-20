import Q484.Crystal.ExceptionMapN6
import Q484.Crystal.DefectField

namespace Q484.Crystal

theorem exceptionMapFamilyN6 (k : Type) [Field k] {K α ι D : Type} [Field K]
    [Algebra k K] [AddCommGroup D] [Module ℚ D] [CharZero K]
    (M : α → ι → Matrix (Fin 2) (Fin 2) K)
    (ρ : α → D →ₗ[ℚ] Matrix (Fin 2) (Fin 2) K)
    (basis : ι → D) (span : Submodule.span ℚ (Set.range basis) = ⊤)
    (realize : ∀ x i, M x i = ρ x (basis i)) (s : Finset α) :
    periodField k (endoEntries (fun y d => ρ y d)) s =
      periodField k (endoEntries M) s := by
  unfold periodField
  simp only [IntermediateField.adjoin_iUnion, exceptionMapN6 k M ρ basis span realize]

#print axioms exceptionMapFamilyN6
end Q484.Crystal
