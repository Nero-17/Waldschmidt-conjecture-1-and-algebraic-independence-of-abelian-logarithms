import Q484.Crystal.ExceptionNeroPolarCount
namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype Ω]

open Classical in
theorem exceptionNeroPolarAccess
    (S : Submodule K ((I → NeroSL K) → K)) (M n : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ n i) (hk : ∀ ω i, k ω i ≤ t ω i)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (hs : ∀ A F, F ∈ S → neroRightTranslate A F ∈ S)
    (h : ∀ G ∈ neroEvenProducts K M, neroPolarFunction t k ℓ c * G ∈ S)
    (nodes : ∀ i, Fin (n i+1) ↪ K)
    (hb : ∀ i (d : ℕ), d ≤ n i → ∀ j : Fin (d+1), (d.choose j.val : K) ≠ 0)
    (d k₀ : I → ℕ) (hd : ∀ i, d i ≤ n i) (hk₀ : ∀ i, k₀ i ≤ d i)
    (β : ∀ i, Fin (d i) → Fin 2) :
    (fun g : I → NeroSL K => ∑ ω, (if t ω = d ∧ k ω = k₀ then c ω else 0) *
      ∏ i, ∏ j, ℓ ω i (fun r => (g i).val r (β i j))) ∈
        neroMultiplierSpace S (neroEvenProducts K M) := by
  let a := neroPolarWordLabel n d k₀ hd hk₀ β
  let b := ∏ i, ((d i).choose (neroPolarWordWeight β i) : K)
  have nz : b ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact hb i (d i) (hd i) (a i).2.1
  have mem := exceptionNeroPolarMerge S M n t k ht hk ℓ c hs h nodes hb a
  let W := neroMultiplierSpace S (neroEvenProducts K M)
  suffices H : b • (fun g : I → NeroSL K => ∑ ω, (if t ω = d ∧ k ω = k₀ then c ω else 0) *
      ∏ i, ∏ j, ℓ ω i (fun r => (g i).val r (β i j))) ∈ W by
    simpa only [inv_smul_smul₀ nz] using W.smul_mem b⁻¹ H
  convert mem using 1
  rw [Finset.sum_filter,Fintype.sum_sigma]
  funext g
  rw [Pi.smul_apply,Finset.smul_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hw : t ω = d ∧ k ω = k₀
  · rw [if_pos hw,exceptionNeroPolarCount n t k ht hk ℓ c d k₀ hd hk₀ β ω hw.1 hw.2]
    rfl
  · rw [if_neg hw,zero_mul,smul_zero,Finset.sum_apply]
    symm
    simpa only [ite_apply, Pi.zero_apply] using
      exceptionNeroPolarAbsent n t k ht hk ℓ c a ω hw g

#print axioms exceptionNeroPolarAccess
end Q484.Crystal
