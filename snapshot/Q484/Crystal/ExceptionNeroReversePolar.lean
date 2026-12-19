import Q484.Crystal.ExceptionNeroReverseColumn
import Q484.Crystal.ExceptionNeroPolarGroup

namespace Q484.Crystal
variable {I Ω K : Type} [Field K] [CharZero K] [Fintype I] [Fintype Ω]

open Classical in
theorem exceptionNeroReversePolar (S : Submodule K ((I → NeroSL K) → K))
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (n d M : I → ℕ) (t k : Ω → I → ℕ)
    (hn : ∀ i, 4 ∣ n i) (hb : ∀ i, 4*d i ≤ n i)
    (ht : ∀ ω i, t ω i ≤ d i) (hM : ∀ i, M i = n i-d i)
    (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (P Q : I → Fin 4 → K × K) (R U : I → Fin 4 → Fin 5 → K)
    (hr : ∀ i (j : Fin 4) (u : Fin 2 → K), fourPolarRead (P i) (Q i) (R i j) (fun _ => u) =
      u 0 ^ j.val * u 1 ^ (3-j.val) * u 0)
    (hu : ∀ i (j : Fin 4) (u : Fin 2 → K), fourPolarRead (P i) (Q i) (U i j) (fun _ => u) =
      u 0 ^ j.val * u 1 ^ (3-j.val) * u 1)
    (phys : ∀ d₀ k₀ : I → ℕ, (∃ ω, t ω = d₀ ∧ k ω = k₀) →
      ∀ m : I → ℕ, (∀ i, m i ≤ M i) → (∀ i, Even (m i)) →
      ∀ f : I → Ω × (I → NeroSL K) → K,
      (∀ i, f i ∈ neroReverseTerms (fun x => ℓ x.1 i ![1,0]) (fun x => ℓ x.1 i ![0,1])
        (fun x => (x.2 i).val) (n i) (d₀ i) (M i) (m i) (P i) (Q i) (R i) (U i)) →
      neroColumnRead (fun ω => if t ω = d₀ ∧ k ω = k₀ then c ω else 0) (∏ i, f i) ∈ S)
    (G : (I → NeroSL K) → K) (hG : G ∈ neroEvenProducts K M) :
    neroPolarFunction t k ℓ c * G ∈ S := by
  suffices H : neroEvenProducts K M ≤ S.comap
      (LinearMap.mul K ((I → NeroSL K) → K) (neroPolarFunction t k ℓ c)) from H hG
  apply Submodule.span_le.mpr
  rintro _ ⟨m,Z,hZ,rfl⟩
  change neroPolarFunction t k ℓ c * (fun g => ∏ i, Z i (g i)) ∈ S
  rw [exceptionNeroPolarGroup t k hk ℓ c,Finset.sum_mul]
  apply S.sum_mem
  intro a ha
  obtain ⟨ω,_,rfl⟩ := Finset.mem_image.mp ha
  rw [smul_mul_assoc]
  apply S.smul_mem
  exact exceptionNeroReverseColumn S ℓ
    (fun ξ => if t ξ = t ω ∧ k ξ = k ω then c ξ else 0)
    n d (t ω) M m (k ω) hn hb (ht ω) hM (fun i => (hZ i).1)
    (et ω) (fun i => (hZ i).2.1) (hk ω) P Q R U hr hu Z (fun i => (hZ i).2.2)
    (phys _ _ ⟨ω,rfl,rfl⟩ m (fun i => (hZ i).1) (fun i => (hZ i).2.1))

#print axioms exceptionNeroReversePolar
end Q484.Crystal
