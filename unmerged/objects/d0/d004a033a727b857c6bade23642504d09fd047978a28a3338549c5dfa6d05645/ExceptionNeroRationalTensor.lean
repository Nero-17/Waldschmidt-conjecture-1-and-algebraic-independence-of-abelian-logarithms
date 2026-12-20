import Q484.Crystal.ExceptionNeroTensorClear
import Q484.Crystal.ExceptionNeroFirstIntegralField

namespace Q484.Crystal
open scoped TensorProduct

theorem periodField_endoEntries_tensor (k : Type) [Field k] {K : Type}
    [Field K] [CharZero K] [Algebra k K] {α S : Type} [AddCommGroup S]
    (N : α → (S ⊗[ℤ] ℚ) →+ Matrix (Fin 2) (Fin 2) K) (t : Finset α) :
    periodField k (endoEntries (fun i s => N i (s ⊗ₜ[ℤ] (1 : ℚ)))) t =
      periodField k (endoEntries (fun i d => N i d)) t := by
  refine periodField_endoEntries_integral k (fun i d => N i d)
    (fun s => s ⊗ₜ[ℤ] (1 : ℚ)) ?_ t
  intro i d
  obtain ⟨n, hn, s, hs⟩ := integral_tensor_clear d
  exact ⟨n, hn, s, by rw [hs, map_nsmul, Nat.cast_smul_eq_nsmul]⟩

#print axioms periodField_endoEntries_tensor
end Q484.Crystal

