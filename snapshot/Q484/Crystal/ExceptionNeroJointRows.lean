import Q484.Crystal.ExceptionNeroFreeColumn
import Q484.Crystal.ExceptionNeroReversePolar

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [Fintype Ω]

/- Every row uses one complete degree and column label, summed over all
polarization indices with that label before the joint readout is tested. -/
open Classical in
def neroJointRows (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (n M : I → ℕ) (t k : Ω → I → ℕ) (w : K) (R U : Fin 4 → Fin 5 → K) :
    Set ((I → NeroSL K) → K) :=
  {Z | ∃ d₀ k₀ : I → ℕ, (∃ ω, t ω = d₀ ∧ k ω = k₀) ∧
    ∃ m : I → ℕ, (∀ i, m i ≤ M i) ∧ (∀ i, Even (m i)) ∧
    ∃ f : I → Ω × (I → NeroSL K) → K,
      (∀ i, f i ∈ neroFreeTerms (fun x => ℓ x.1 i) (fun x => x.2 i)
        (n i) (d₀ i) (M i) (m i)
        (neroConcreteNormalize (neroConcreteP w)) (neroConcreteNormalize (neroConcreteQ w)) R U) ∧
      Z = neroColumnRead (fun ω => if t ω = d₀ ∧ k ω = k₀ then c ω else 0) (∏ i, f i)}

open Classical in
theorem exceptionNeroJointRows (S : Submodule K ((I → NeroSL K) → K))
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (n d M : I → ℕ) (t k : Ω → I → ℕ)
    (hn : ∀ i, 4 ∣ n i) (hb : ∀ i, 4*d i ≤ n i)
    (ht : ∀ ω i, t ω i ≤ d i) (hM : ∀ i, M i = n i-d i)
    (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (w : K) (hw : w^2 = -3) (R U : Fin 4 → Fin 5 → K) :
    let P := neroConcreteNormalize (neroConcreteP w)
    let Q := neroConcreteNormalize (neroConcreteQ w)
    (∀ j (u : Fin 2 → K), fourPolarRead P Q (R j) (fun _ => u) =
      u 0 ^ j.val * u 1 ^ (3-j.val) * u 0) →
    (∀ j (u : Fin 2 → K), fourPolarRead P Q (U j) (fun _ => u) =
      u 0 ^ j.val * u 1 ^ (3-j.val) * u 1) →
    neroJointRows ℓ c n M t k w R U ⊆ S →
    ∀ G ∈ neroEvenProducts K M, neroPolarFunction t k ℓ c * G ∈ S := by
  intro P Q hr hu rows
  refine exceptionNeroReversePolar S ℓ c n d M t k hn hb ht hM et hk
    (fun _ => P) (fun _ => Q) (fun _ => R) (fun _ => U)
    (fun _ => hr) (fun _ => hu) ?_
  intro d₀ k₀ appears m hm em
  refine exceptionNeroFreeColumn S ℓ
    (fun ω => if t ω = d₀ ∧ k ω = k₀ then c ω else 0)
    n d₀ M m w hw R U hr hu ?_
  intro f hf
  exact rows ⟨d₀,k₀,appears,m,hm,em,f,hf,rfl⟩

#print axioms exceptionNeroJointRows
end Q484.Crystal
