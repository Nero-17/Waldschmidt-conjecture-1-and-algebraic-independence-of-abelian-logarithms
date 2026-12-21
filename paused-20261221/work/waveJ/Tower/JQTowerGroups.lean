import Q484.Local.GroupedCorrection
import JQTowerLength

namespace Q484.HeightGrid

theorem towerGroupedRankBudget {I D F : Type} [Fintype I] [DecidableEq I]
    [Fintype D] [Field F] (r : ℝ) (hr : 8 ≤ r) (N c : ℕ)
    (idx : I ≃ Σ j : Fin (N / ⌈r^60⌉₊), Fin (towerBlockLength N ⌈r^60⌉₊ j) × D)
    (U : Matrix I I F)
    (h : (1 - U).rank ≤ ∑ _ : Fin (N / ⌈r^60⌉₊), c * Fintype.card D) :
    ((1 - U).rank : ℝ) * r^31 ≤ (Fintype.card I : ℝ) * (2 * (c : ℝ)) := by
  have hp : 0 < r := by linarith
  have hl : r^31 ≤ (⌈r^60⌉₊ : ℝ) :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ r) (by decide : 31 ≤ 60)).trans (Nat.le_ceil _)
  have hc : (1 - U).rank * ⌈r^60⌉₊ ≤ Fintype.card I * c := by
    rw [Fintype.card_congr idx, Fintype.card_sigma, Finset.sum_mul]
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [Fintype.card_prod, Fintype.card_fin]
    calc
      c * Fintype.card D * ⌈r^60⌉₊ = ⌈r^60⌉₊ * Fintype.card D * c := by ring
      _ ≤ _ := by
        unfold towerBlockLength
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  calc
    _ ≤ ((1 - U).rank : ℝ) * (⌈r^60⌉₊ : ℝ) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    _ ≤ (Fintype.card I : ℝ) * (c : ℝ) := by exact_mod_cast hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) c])
      (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
theorem towerGridCorrectionBudget {D F : Type} [Fintype D] [DecidableEq D]
    [Field F] (r : ℝ) (hr : 8 ≤ r) (N c : ℕ) (enough : ⌈r^60⌉₊ ≤ N)
    (P : Matrix (Fin N × D) (Fin N × D) F → Prop)
    (h : ∃ U : Matrix (Fin N × D) (Fin N × D) F,
      (1 - U).rank ≤ (∑ _ : Fin (N / ⌈r^60⌉₊), c * Fintype.card D) ∧ P U) :
    ∃ U : Matrix (Fin N × D) (Fin N × D) F,
      ((1 - U).rank : ℝ) * r^31 ≤ (Fintype.card (Fin N × D) : ℝ) * (2 * (c : ℝ)) ∧
      P U := by
  obtain ⟨U, hu, rest⟩ := h
  have hs : 0 < ⌈r^60⌉₊ := Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < r) _)
  exact ⟨U, towerGroupedRankBudget (I := Fin N × D) (D := D) (F := F) r hr N c (towerGridEquiv D hs enough) U hu, rest⟩

end Q484.HeightGrid
