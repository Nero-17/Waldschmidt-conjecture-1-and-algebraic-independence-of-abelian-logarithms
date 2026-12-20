import Q484.Crystal.ExceptionFourPolarProduct

namespace Q484.Crystal

/-- Complete four-slot blocks and any remaining linear slots share the
same common factor. In particular the remaining length can be zero or two. -/
theorem exceptionNeroFillGroups {K X I : Type} [Field K] [Fintype I] {l : ℕ}
    (S : Submodule K (X → K)) (F : X → K)
    (z : X → I → Fin 4 → Fin 2 → K) (w : X → Fin l → Fin 2 → K)
    (p q : Fin 4 → K × K) (c : I → Fin 5 → K)
    (τ : Fin l → (Fin 2 → K) →ₗ[K] K)
    (h : ∀ ρ : I → Fin 4 → (Fin 2 → K) →ₗ[K] K,
      (fun x => F x * (∏ i, ∏ j, ρ i j (z x i j)) * ∏ j, τ j (w x j)) ∈ S) :
    (fun x => F x * (∏ i, fourPolarRead p q (c i) (z x i)) * ∏ j, τ j (w x j)) ∈ S := by
  classical
  choose A hA using fun i => fourPolarReadTensor (R := K) p q (c i)
  have mem : (∑ e : I → Fin 4 → Fin 2,
      (∏ i, A i (e i)) • (fun x => F x * (∏ i, ∏ j, z x i j (e i j)) *
        ∏ j, τ j (w x j))) ∈ S := by
    apply S.sum_mem
    intro e _
    exact S.smul_mem _ (h (fun i j => LinearMap.proj (e i j)))
  convert mem using 1
  funext x
  simp_rw [← hA]
  rw [Fintype.prod_sum (κ := fun _ : I => Fin 4 → Fin 2)
    (fun i u => A i u * ∏ j, z x i j (u j)), Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ => by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
    ring

#print axioms exceptionNeroFillGroups
end Q484.Crystal
