import Mathlib

namespace Q484.U23Round

/-- Extend only the selected, good sample entries. The same array carries
the full conjugation identity and all the local register certificates. -/
theorem goodExtension {V L E A B : Type} (places : Finset V)
    (conj : E → E) (inv : Function.Involutive conj)
    (good : V → L → E → Prop)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conj τ))
    (Y : V → L → E → A → B → ℂ)
    (hy : ∀ v ∈ places, ∀ i τ, good v i τ →
      ∀ a b, Y v i (conj τ) a b = star (Y v i τ a b))
    (model : V → L → E → (A → B → ℂ) → Prop)
    (hm : ∀ v ∈ places, ∀ i τ, good v i τ → model v i τ (Y v i τ)) :
    ∃ Z : V → L → E → A → B → ℂ,
      (∀ v i τ a b, Z v i (conj τ) a b = star (Z v i τ a b)) ∧
      (∀ v ∈ places, ∀ i τ, good v i τ → Z v i τ = Y v i τ) ∧
      (∀ v ∈ places, ∀ i τ, good v i τ → model v i τ (Z v i τ)) ∧
      (∀ v i τ, ¬ (v ∈ places ∧ good v i τ) → Z v i τ = 0) := by
  classical
  let Z := fun v i τ => if v ∈ places ∧ good v i τ then Y v i τ else 0
  have agree : ∀ v ∈ places, ∀ i τ, good v i τ → Z v i τ = Y v i τ := by
    intro v hv i τ h
    exact if_pos ⟨hv, h⟩
  refine ⟨Z, ?_, agree, ?_, ?_⟩
  · intro v i τ a b
    by_cases h : v ∈ places ∧ good v i τ
    · rw [agree v h.1 i (conj τ) (stable v h.1 i τ h.2), agree v h.1 i τ h.2]
      exact hy v h.1 i τ h.2 a b
    · have hc : ¬ (v ∈ places ∧ good v i (conj τ)) := by
        intro hh
        exact h ⟨hh.1, by simpa only [inv τ] using stable v hh.1 i (conj τ) hh.2⟩
      simp only [Z, if_neg h, if_neg hc, Pi.zero_apply, star_zero]
  · intro v hv i τ h
    rw [agree v hv i τ h]
    exact hm v hv i τ h
  · intro v i τ h
    exact if_neg h

end Q484.U23Round
