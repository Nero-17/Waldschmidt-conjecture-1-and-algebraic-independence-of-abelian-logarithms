import Mathlib

namespace Q484.Measure

abbrev N15Index (g t : ℕ) := (Fin g ⊕ Fin g) ⊕ Fin t

theorem n15_length_iff (g t : ℕ) :
    Fintype.card (N15Index g t) = 2*g+t ∧
    (0 < Fintype.card (N15Index g t) ↔ 0 < g ∨ 0 < t) := by
  simp only [N15Index, Fintype.card_sum, Fintype.card_fin]
  omega

theorem n15_length (g t r : ℕ) (hr : 2 ≤ r) (hne : Nonempty (N15Index g t)) :
    let n := Fintype.card (N15Index g t)
    (t = 0 → n = 2*g) ∧ (g = 0 → n = t) ∧ n = 2*g+t ∧ 0 < n ∧ 2 ≤ n*r := by
  letI := hne
  have hpos : 0 < Fintype.card (N15Index g t) := Fintype.card_pos
  have hlen := (n15_length_iff g t).1
  dsimp only
  refine ⟨by omega, by omega, hlen, hpos, ?_⟩
  have hone : 1 ≤ Fintype.card (N15Index g t) := hpos
  exact hr.trans (by simpa only [one_mul] using Nat.mul_le_mul_right r hone)

theorem n15_main_length (g r : ℕ) (hr : 2 ≤ r) (hg : 0 < g) :
    Fintype.card (N15Index g 0) = 2*g ∧ 0 < 2*g ∧ 2 ≤ 2*g*r := by
  have h := n15_length g 0 r hr ⟨Sum.inl (Sum.inl ⟨0,hg⟩)⟩
  have he := h.1 rfl
  exact ⟨he, by omega, by rw [← he]; exact h.2.2.2.2⟩

end Q484.Measure
