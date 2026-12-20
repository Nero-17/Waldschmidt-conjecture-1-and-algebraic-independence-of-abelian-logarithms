import Q484.Crystal.ExceptionNeroFreeTerms
import Q484.Crystal.ExceptionNeroReverseColumn

namespace Q484.Crystal
variable {K I Ω : Type} [Field K] [CharZero K] [Fintype I] [Fintype Ω]

theorem exceptionNeroFreeColumn (S : Submodule K ((I → NeroSL K) → K))
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K)
    (n t M m : I → ℕ) (w : K) (hw : w^2 = -3)
    (R U : Fin 4 → Fin 5 → K) :
    let P := neroConcreteNormalize (neroConcreteP w)
    let Q := neroConcreteNormalize (neroConcreteQ w)
    (∀ d (u : Fin 2 → K), fourPolarRead P Q (R d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 0) →
    (∀ d (u : Fin 2 → K), fourPolarRead P Q (U d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 1) →
    (∀ f : I → Ω × (I → NeroSL K) → K,
      (∀ i, f i ∈ neroFreeTerms (fun x => ℓ x.1 i) (fun x => x.2 i)
        (n i) (t i) (M i) (m i) P Q R U) →
      neroColumnRead c (∏ i, f i) ∈ S) →
    ∀ f : I → Ω × (I → NeroSL K) → K,
      (∀ i, f i ∈ neroReverseTerms (fun x => ℓ x.1 i ![1,0]) (fun x => ℓ x.1 i ![0,1])
        (fun x => (x.2 i).val) (n i) (t i) (M i) (m i) P Q R U) →
      neroColumnRead c (∏ i, f i) ∈ S := by
  intro P Q hr hu phys f hf
  let E := fun i => neroFreeTerms (fun x : Ω × (I → NeroSL K) => ℓ x.1 i)
    (fun x => x.2 i) (n i) (t i) (M i) (m i) P Q R U
  have h (i : I) : f i ∈ Submodule.span K (E i) :=
    exceptionNeroFreeTerms (fun x : Ω × (I → NeroSL K) => ℓ x.1 i)
      (fun x => x.2 i) (n i) (t i) (M i) (m i) w hw R U hr hu (hf i)
  simpa only [one_mul] using
    exceptionNeroReverseProduct E f h (neroColumnRead c) S Finset.univ 1
      (fun a ha => by simpa only [one_mul] using phys a (fun i => ha i (Finset.mem_univ i)))

#print axioms exceptionNeroFreeColumn
end Q484.Crystal
