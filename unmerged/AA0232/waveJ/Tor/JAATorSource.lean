import JVTorNorm

namespace Q484.Local

theorem fwSingleSectionGridFloor {Grid : Type} [Fintype Grid]
    (s : Grid → ℝ) (N : ℕ) (C ε : ℝ)
    (h : ((Finset.univ.filter (fun x => s x ≤ 1 / (N : ℝ))).card : ℝ) ≤
      C * (N : ℝ) ^ (-ε) * Fintype.card Grid) :
    (Finset.univ.filter (fun x => s x ≤ 1 / (N : ℝ))).card ≤
      ⌊C * (N : ℝ) ^ (-ε) * Fintype.card Grid⌋₊ :=
  Nat.le_floor h

theorem fwSingleSectionRowFloor {Row Grid : Type} [Fintype Row] [Fintype Grid]
    [Nonempty Row] [Nonempty Grid] {n : ℕ}
    (v : Row ≃ (Fin (n + 1) → Grid)) (i : Fin (n + 1))
    (s : Grid → ℝ) (N : ℕ) (C ε : ℝ)
    (h : ((Finset.univ.filter (fun x => s x ≤ 1 / (N : ℝ))).card : ℝ) ≤
      C * (N : ℝ) ^ (-ε) * Fintype.card Grid) :
    (Finset.univ.filter (fun x => s (v x i) ≤ 1 / (N : ℝ))).card ≤
      ⌊C * (N : ℝ) ^ (-ε) * Fintype.card Row⌋₊ := by
  refine fwSingleSectionGridFloor (fun x => s (v x i)) N C ε ?_
  have hr : 0 < (Fintype.card Row : ℝ) := by exact_mod_cast Fintype.card_pos
  have hg : 0 < (Fintype.card Grid : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hr).mp
  rw [fw_ratio_row_sublevel v i s (1 / (N : ℝ))]
  exact (div_le_iff₀ hg).mpr h

end Q484.Local
