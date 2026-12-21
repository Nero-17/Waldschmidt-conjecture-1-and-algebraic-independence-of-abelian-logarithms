import Mathlib

namespace Q484.JACMColumns

/- Lines 2020–2023. Take e to be (changeDivision shift).toEquiv.
   The column hypothesis is the cardinal identity for a zero fibre.
   Distinct columns need not have disjoint exceptional rows. -/
theorem omitted_fraction_after_relabel
    {G : Type*} [Fintype G] [Nonempty G] {N r : ℕ} (hN : 0 < N)
    (e : G ≃ G) (bad : Fin (r + 2) → Finset G) (omitted : Finset G)
    (hf : ∀ i, (bad i).card * N ^ 2 = Fintype.card G)
    (hc : ∀ x ∈ omitted, ∃ i, e x ∈ bad i) :
    (omitted.map e.toEmbedding).card = omitted.card ∧
    (omitted.card : ℚ) / (Fintype.card G : ℚ) ≤
      ((r : ℚ) + 2) / (N : ℚ) ^ 2 := by
  classical
  refine ⟨by simp, ?_⟩
  have incl : omitted.map e.toEmbedding ⊆ Finset.univ.biUnion bad := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨i, hi⟩ := hc x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have count : omitted.card * N ^ 2 ≤ (r + 2) * Fintype.card G := by
    calc
      omitted.card * N ^ 2 = (omitted.map e.toEmbedding).card * N ^ 2 := by
        rw [Finset.card_map]
      _ ≤ (∑ i, (bad i).card) * N ^ 2 :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card incl).trans
          (by apply Finset.card_biUnion_le))
      _ = (r + 2) * Fintype.card G := by
        rw [Finset.sum_mul]
        simp [hf]
  have hG : 0 < Fintype.card G := Fintype.card_pos
  apply (div_le_div_iff₀ (by positivity : (0 : ℚ) < Fintype.card G)
    (by positivity : (0 : ℚ) < (N : ℚ) ^ 2)).mpr
  exact_mod_cast count

end Q484.JACMColumns
