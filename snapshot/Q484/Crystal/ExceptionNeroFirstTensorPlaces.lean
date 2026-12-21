import Q484.Crystal.ExceptionNeroFirstIntegralPlaces
import Q484.Crystal.ExceptionNeroTensorClear
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite TensorProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency true

theorem firstTensorDen {S D : Type} [AddCommGroup S] [AddCommGroup D]
    (index : (S ⊗[ℤ] ℚ) ≃+ D) (d : D) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ s, index (s ⊗ₜ[ℤ] (1 : ℚ)) = n • d := by
  obtain ⟨n, hn, s, hs⟩ := integral_tensor_clear (index.symm d)
  exact ⟨n, hn, s, by rw [hs, map_nsmul, index.apply_symm_apply]⟩

theorem firstTensorPlaces (k : Type) [Field k] {K α D : Type} [Field K] [CharZero K]
    [Algebra k K] [AddCommGroup D] (N : α → D →+ Matrix (Fin 2) (Fin 2) K)
    {S : α → Type} [∀ i, AddCommGroup (S i)] (index : ∀ i, (S i ⊗[ℤ] ℚ) ≃+ D)
    (t : Finset α) :
    periodField k (fun i => Set.range (fun z : S i × Fin 2 × Fin 2 =>
      N i (index i (z.1 ⊗ₜ[ℤ] (1 : ℚ))) z.2.1 z.2.2)) t =
      periodField k (endoEntries (fun i d => N i d)) t :=
  firstIntegralPlaces k N (fun i (s : S i) => index i (s ⊗ₜ[ℤ] (1 : ℚ)))
    (fun i => firstTensorDen (index i)) t

#print axioms firstTensorPlaces
end Q484.Crystal.NeroFirstCopy
