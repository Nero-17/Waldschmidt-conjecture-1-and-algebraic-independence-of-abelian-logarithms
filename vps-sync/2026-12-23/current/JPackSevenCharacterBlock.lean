import JPackSevenActualShell

namespace Q484.PackSeven

-- Q484, line 879. Each axis may have its own half-open interval.
theorem n6_character_block_shift {d L N J : ℕ}
    (l w u₀ : Fin d → ℤ) (ν : Fin d → ℕ)
    (hblock : ∀ i, 0 ≤ l i ∧ l i + w i ≤ (N : ℤ))
    (hint : ∀ i, l i + (L : ℤ) ≤ u₀ i ∧ u₀ i < l i + w i - (L : ℤ))
    (hν : (∑ i, ν i) < J) {u : Fin d → ℤ} (hu : u ∈ integerBox d L) :
    ∃ v : Fin d → ℤ, v = u₀ + u ∧
      (∀ i, l i ≤ v i ∧ v i < l i + w i ∧ 0 ≤ v i ∧ v i < (N : ℤ)) ∧
      (∀ i, u₀ i + (N : ℤ) * (ν i : ℤ) + u i =
        v i + (N : ℤ) * (ν i : ℤ)) ∧
      (∑ i, ν i) < J := by
  refine ⟨u₀ + u, rfl, ?_, ?_, hν⟩
  · intro i
    change l i ≤ u₀ i + u i ∧ u₀ i + u i < l i + w i ∧
      0 ≤ u₀ i + u i ∧ u₀ i + u i < (N : ℤ)
    obtain ⟨hl, hr⟩ := hblock i
    obtain ⟨ha, hb⟩ := hint i
    obtain ⟨hm, hp⟩ := abs_le.mp (mem_box.mp hu i)
    omega
  · intro i
    exact add_right_comm _ _ _

theorem n6_character_escape_near_face {d L : ℕ}
    (l w u₀ : Fin d → ℤ) {u : Fin d → ℤ} (hu : u ∈ integerBox d L)
    (hexit : ¬ ∀ i, l i ≤ u₀ i + u i ∧ u₀ i + u i < l i + w i) :
    ∃ i, u₀ i < l i + (L : ℤ) ∨ l i + w i - (L : ℤ) ≤ u₀ i := by
  by_contra! h
  apply hexit
  intro i
  obtain ⟨ha, hb⟩ := h i
  obtain ⟨hm, hp⟩ := abs_le.mp (mem_box.mp hu i)
  omega

end Q484.PackSeven
