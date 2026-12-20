import Q484.Crystal.ExceptionNeroPolarForward
import Q484.Crystal.ExceptionNeroPhysicalDegree

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I] [Fintype Ω]

open Classical in
theorem exceptionNeroPhysicalJoint (p q : Fin 4 → K × K)
    (det : (exceptionFourMatrix p q).det ≠ 0) :
    ∃ r s : Fin 4 → Fin 5 → K,
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (r d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 0) ∧
      (∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (s d) (fun _ => u) =
        u 0 ^ d.val * u 1 ^ (3-d.val) * u 1) ∧
      ∀ (S : Submodule K ((I → NeroSL K) → K)) (M n : I → ℕ) (t k : Ω → I → ℕ)
        (_ : ∀ ω i, t ω i ≤ n i) (_ : ∀ ω i, k ω i ≤ t ω i)
        (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
        (_ : ∀ A F, F ∈ S → neroRightTranslate A F ∈ S)
        (_ : ∀ G ∈ neroEvenProducts K M, neroPolarFunction t k ℓ c * G ∈ S)
        (d J l k₀ : I → ℕ) (_ : ∀ i, J i ≤ d i) (_ : ∀ i, d i ≤ n i)
        (_ : ∀ i, k₀ i ≤ d i)
        (D : ∀ i, Fin (d i-J i) → Fin 4)
        (v : ∀ i, Fin (d i-J i) → Fin 4 → Fin 2 → K)
        (a : ∀ i, Fin (J i) → Fin 2)
        (w : ∀ i, Fin (l i-4*(d i-J i)) → Fin 2 → K)
        (e : ∀ i, Fin (l i-4*(d i-J i)) → Fin 2)
        (_ : ∀ i, 3*(d i-J i)+(l i-4*(d i-J i))+J i ≤ M i ∧
          Even (3*(d i-J i)+(l i-4*(d i-J i))+J i)),
      (fun g : I → NeroSL K =>
        (∑ ω, (if t ω = d ∧ k ω = k₀ then c ω else 0) *
          ∏ i, ∏ j, ℓ ω i (neroPhysicalH p q r s (D i) (v i) (a i) (g i) j)) *
          ∏ i, neroPhysicalP (w i) (e i) (g i)) ∈ S := by
  obtain ⟨r,s,hr,hs,degree⟩ := exceptionNeroPhysicalDegree p q det
  refine ⟨r,s,hr,hs,?_⟩
  intro S M n t k ht hk ℓ c stable h d J l k₀ hj hd hk₀ D v a w e bound
  let d' := fun i => d i-J i+J i
  have eq : d = d' := funext fun i => (Nat.sub_add_cancel (hj i)).symm
  have hc (ω : Ω) : (if t ω = d ∧ k ω = k₀ then c ω else 0) =
      (if t ω = d' ∧ k ω = k₀ then c ω else 0) := by rw [eq]
  simp only [hc]
  exact exceptionNeroPolarForward S M n t k ht hk ℓ c stable h d' k₀
    (fun i => by rw [← eq]; exact hd i) (fun i => by rw [← eq]; exact hk₀ i)
    (fun i => 3*(d i-J i)+(l i-4*(d i-J i))+J i)
    (fun i => neroPhysicalH p q r s (D i) (v i) (a i))
    (fun i => neroPhysicalP (w i) (e i)) bound
    (fun i => degree (d i) (J i) (l i) (D i) (v i) (a i) (w i) (e i))

#print axioms exceptionNeroPhysicalJoint
end Q484.Crystal
