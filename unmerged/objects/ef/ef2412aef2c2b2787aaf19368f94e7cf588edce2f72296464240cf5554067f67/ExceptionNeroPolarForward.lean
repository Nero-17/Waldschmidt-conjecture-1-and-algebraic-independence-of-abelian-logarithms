import Q484.Crystal.ExceptionNeroPolarAccess
import Q484.Crystal.ExceptionNeroPhysicalForward

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype Ω]

open Classical in
theorem exceptionNeroPolarForward
    (S : Submodule K ((I → NeroSL K) → K)) (M n : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ n i) (hk : ∀ ω i, k ω i ≤ t ω i)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (hs : ∀ A F, F ∈ S → neroRightTranslate A F ∈ S)
    (h : ∀ G ∈ neroEvenProducts K M, neroPolarFunction t k ℓ c * G ∈ S)
    (d k₀ : I → ℕ) (hd : ∀ i, d i ≤ n i) (hk₀ : ∀ i, k₀ i ≤ d i)
    (N : I → ℕ) (H : ∀ i, NeroSL K → Fin (d i) → Fin 2 → K) (P : I → NeroSL K → K)
    (bound : ∀ i, N i ≤ M i ∧ Even (N i))
    (degree : ∀ i (b : Fin (d i) → Fin 2),
      (fun g : NeroSL K => (∏ j, (g.val⁻¹).mulVec (H i g j) (b j)) * P i g) ∈
        Submodule.span K (exceptionFourWords (neroDropLinear K) {1} (N i))) :
    (fun g : I → NeroSL K =>
      (∑ ω, (if t ω = d ∧ k ω = k₀ then c ω else 0) *
        ∏ i, ∏ j, ℓ ω i (H i (g i) j)) * ∏ i, P i (g i)) ∈ S := by
  let nodes : ∀ i, Fin (n i+1) ↪ K := fun i =>
    ⟨fun j => (j.val : K), fun _ _ eq => Fin.ext (Nat.cast_injective eq)⟩
  have hb (i : I) (u : ℕ) (_ : u ≤ n i) (j : Fin (u+1)) : (u.choose j.val : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  exact exceptionNeroPhysicalForward S d M N ℓ
    (fun ω => if t ω = d ∧ k ω = k₀ then c ω else 0) H P
    (exceptionNeroPolarAccess S M n t k ht hk ℓ c hs h nodes hb d k₀ hd hk₀) bound degree

#print axioms exceptionNeroPolarForward
end Q484.Crystal
