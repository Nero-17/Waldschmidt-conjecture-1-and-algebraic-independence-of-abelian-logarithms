import Q484.Crystal.ExceptionNeroPolarExpand
import Q484.Crystal.ExceptionNeroEvenProducts

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype Ω]

def neroPolarLabel (n : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ n i) (hk : ∀ ω i, k ω i ≤ t ω i)
    (a : Σ ω, ∀ i, Fin (t ω i + 1)) (i : I) : NeroPeterIndex (n i) :=
  ⟨⟨t a.1 i,Nat.lt_succ_of_le (ht a.1 i)⟩,a.2 i,⟨k a.1 i,Nat.lt_succ_of_le (hk a.1 i)⟩⟩

open Classical in
theorem exceptionNeroPolarMerge
    (S : Submodule K ((I → NeroSL K) → K)) (M n : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ n i) (hk : ∀ ω i, k ω i ≤ t ω i)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (hs : ∀ A F, F ∈ S → neroRightTranslate A F ∈ S)
    (h : ∀ G ∈ neroEvenProducts K M, neroPolarFunction t k ℓ c * G ∈ S)
    (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0)
    (a : ∀ i, NeroPeterIndex (n i)) :
    (∑ j ∈ Finset.univ.filter (fun j => neroPolarLabel n t k ht hk j = a), neroPolarTerm t ℓ c j)
      ∈ neroMultiplierSpace S (neroEvenProducts K M) := by
  exact exceptionNeroMultiplierMerge S (neroEvenProducts K M) hs
    (exceptionNeroEvenProductsShift M) _ h n nodes hb (neroPolarLabel n t k ht hk)
    (neroPolarTerm t ℓ c) (exceptionNeroPolarExpand t k ℓ c) a

#print axioms exceptionNeroPolarMerge
end Q484.Crystal

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [Fintype I] [DecidableEq I]

open Classical in
theorem exceptionNeroPolarAbsent (n : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ n i) (hk : ∀ ω i, k ω i ≤ t ω i)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (a : ∀ i, NeroPeterIndex (n i)) (ω : Ω)
    (absent : ¬ (t ω = (fun i => (a i).1.val) ∧ k ω = (fun i => (a i).2.2.val)))
    (g : I → NeroSL K) :
    (∑ j : ∀ i, Fin (t ω i + 1),
      if neroPolarLabel n t k ht hk ⟨ω,j⟩ = a then neroPolarTerm t ℓ c ⟨ω,j⟩ g else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  intro e
  apply absent
  rw [← e]
  exact ⟨rfl,rfl⟩

#print axioms exceptionNeroPolarAbsent
end Q484.Crystal
