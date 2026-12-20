import Q484.JointCrystal.CMReferenceTransport

namespace Q484.JointCrystal
open Q484.Crystal
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {K α ι G : Type} [Field K] [CharZero K] [DecidableEq α] [Group G] [MulAction G α]
    (σ : G → K ≃ₐ[ℚ] K) (M : α → ι → Matrix (Fin 2) (Fin 2) K)

variable
    (h : ∀ (g : G) (x : α), ∃ (A D : Matrix (Fin 2) (Fin 2) (algebraicClosure ℚ K))
      (n : ℕ), n ≠ 0 ∧ A * D = (n : algebraicClosure ℚ K) • 1 ∧
      ∀ j, ∃ l, (algebraMap (algebraicClosure ℚ K) K).mapMatrix A * (M x j).map (σ g) =
        M (g • x) l * (algebraMap (algebraicClosure ℚ K) K).mapMatrix A)
    (bounds : periodBounds (algebraicClosure ℚ K) (endoEntries M))
include h bounds

theorem cmReferenceNoOrbit (s : Finset α) (hs : ¬ ∃ x : α, ∀ g : G, g • x ∈ s) :
    Algebra.trdeg (algebraicClosure ℚ K) (periodField (algebraicClosure ℚ K) (endoEntries M) s) =
      ((3 * s.card : ℕ) : Cardinal) :=
  transported_period_full σ M (cmReferenceTransport σ M h) bounds s hs

theorem cmReferenceLongOrbit (s : Finset α)
    (moving : ∀ x ∈ s, ∃ g : G, g • x ≠ x)
    (long : ∀ x ∈ s, (∃ g : G, g • x ≠ x) → s.card < (MulAction.orbit G x).ncard) :
    Algebra.trdeg (algebraicClosure ℚ K) (periodField (algebraicClosure ℚ K) (endoEntries M) s) =
      ((3 * s.card : ℕ) : Cardinal) := by
  apply cmReferenceNoOrbit σ M h bounds s
  rintro ⟨x,hx⟩
  have xs : x ∈ s := by simpa using hx 1
  have sub : MulAction.orbit G x ⊆ (s : Set α) := by
    rintro _ ⟨g,rfl⟩
    exact hx g
  apply (long x xs (moving x xs)).not_ge
  simpa using Set.ncard_le_ncard sub s.finite_toSet

#print axioms cmReferenceNoOrbit
#print axioms cmReferenceLongOrbit
end Q484.JointCrystal
