import Q484.Crystal.ExceptionNeroRightWords
import Q484.Crystal.ExceptionNeroEvenProducts
namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype Ω]

/-- An external product of independently bounded inverse readouts
multiplies the whole right column, with no separate pure-power hypothesis. -/
theorem exceptionNeroPhysicalForward (S : Submodule K ((I → NeroSL K) → K))
    (t M n : I → ℕ) (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (H : ∀ i, NeroSL K → Fin (t i) → Fin 2 → K) (P : I → NeroSL K → K)
    (col : ∀ β : ∀ i, Fin (t i) → Fin 2,
      (fun g : I → NeroSL K => ∑ ω, c ω * ∏ i, ∏ k,
        ℓ ω i (fun r => (g i).val r (β i k))) ∈ neroMultiplierSpace S (neroEvenProducts K M))
    (bound : ∀ i, n i ≤ M i ∧ Even (n i))
    (degree : ∀ i (b : Fin (t i) → Fin 2),
      (fun g : NeroSL K => (∏ k, (g.val⁻¹).mulVec (H i g k) (b k)) * P i g) ∈
        Submodule.span K (exceptionFourWords (neroDropLinear K) {1} (n i))) :
    (fun g : I → NeroSL K =>
      (∑ ω, c ω * ∏ i, ∏ k, ℓ ω i (H i (g i) k)) * ∏ i, P i (g i)) ∈ S := by
  let F := fun (β : ∀ i, Fin (t i) → Fin 2) (g : I → NeroSL K) =>
    ∑ ω, c ω * ∏ i, ∏ k, ℓ ω i (fun r => (g i).val r (β i k))
  let G := fun (β : ∀ i, Fin (t i) → Fin 2) (i : I) (g : NeroSL K) =>
    (∏ k, (g.val⁻¹).mulVec (H i g k) (β i k)) * P i g
  have mem : (∑ β, F β * (fun g : I → NeroSL K => ∏ i, G β i (g i))) ∈ S := by
    apply Submodule.sum_mem
    intro β _
    apply col β
    exact Submodule.subset_span ⟨n,G β,fun i => ⟨(bound i).1,(bound i).2,degree i (β i)⟩,rfl⟩
  convert mem using 1
  funext g
  rw [exceptionNeroRightWords t g ℓ c (fun i => H i (g i)), Finset.sum_mul,Finset.sum_apply]
  exact Finset.sum_congr rfl fun β _ => by
    simp only [Pi.mul_apply,F,G,Finset.prod_mul_distrib,mul_assoc]

#print axioms exceptionNeroPhysicalForward
end Q484.Crystal
