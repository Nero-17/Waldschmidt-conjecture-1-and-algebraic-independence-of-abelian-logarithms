import Mathlib

namespace Q484.U23Round

/-- Distinct retained Laurent exponents after the common dyadic cutoff. -/
theorem retained_card (support : Finset ℤ) (m degree : ℕ)
    (bound : ∀ i ∈ support, |i| ≤ (degree : ℤ)) :
    (support.filter (fun i => -(m : ℤ) ≤ i)).card ≤
      min m degree + degree + 1 := by
  have sub : support.filter (fun i => -(m : ℤ) ≤ i) ⊆
      Finset.Icc (-(↑(min m degree) : ℤ)) (degree : ℤ) := by
    intro i hi
    obtain ⟨hi, hcut⟩ := Finset.mem_filter.mp hi
    obtain ⟨hl, hu⟩ := abs_le.mp (bound i hi)
    exact Finset.mem_Icc.mpr ⟨by omega, hu⟩
  refine (Finset.card_le_card sub).trans ?_
  rw [Int.card_Icc]
  omega

/-- The whole exponent window controls how many evaluations suffice
for a common interpolation before deleting the low powers. -/
theorem window_card (support : Finset ℤ) (U t s : ℕ)
    (bound : ∀ i ∈ support, |i| ≤ (↑(2 ^ U * (1 + t * (2 + 2 * s)) : ℕ) : ℤ)) :
    support.card ≤ 2 * (2 ^ U * (1 + t * (2 + 2 * s))) + 1 := by
  have h := retained_card support (2 ^ U * (1 + t * (2 + 2 * s))) _ bound
  have hall : support.filter (fun i => -(↑(2 ^ U * (1 + t * (2 + 2 * s)) : ℕ) : ℤ) ≤ i) =
      support := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨And.left, fun hi => ⟨hi, (abs_le.mp (bound i hi)).1⟩⟩
  rw [hall, min_self] at h
  simpa only [two_mul] using h

end Q484.U23Round

namespace Q484.U23Round

open scoped Classical

/-- Restricting the place, sample, embedding indices in BoundaryPaperN6
to the good triples preserves the same counting budget. -/
theorem good_triples_card {V L E : Type*} [Fintype L] [Fintype E]
    (places : Finset V) (good : V → L → E → Prop)
    (stage : ℕ) (h : Fintype.card (↥places × L × E) ≤ 2 ^ (stage ^ 2)) :
    Fintype.card {p : ↥places × L × E // good p.1.val p.2.1 p.2.2} ≤
      2 ^ (stage ^ 2) := by
  refine le_trans ?_ h
  exact Fintype.card_le_of_injective (fun p => p.val) Subtype.val_injective

/-- Cardinality remains bounded after identifying conjugate samples,
even if fixed real embeddings occur. -/
theorem good_image_card {V L E R : Type*} [Fintype L] [Fintype E] [DecidableEq R]
    (places : Finset V) (good : V → L → E → Prop)
    (representative : (↥places × L × E) → R)
    (stage : ℕ) (h : Fintype.card (↥places × L × E) ≤ 2 ^ (stage ^ 2)) :
    ((Finset.univ.filter (fun p : ↥places × L × E =>
      good p.1.val p.2.1 p.2.2)).image representative).card ≤ 2 ^ (stage ^ 2) := by
  apply Finset.card_image_le.trans
  exact (Finset.card_filter_le _ _).trans (by simpa using h)

end Q484.U23Round
