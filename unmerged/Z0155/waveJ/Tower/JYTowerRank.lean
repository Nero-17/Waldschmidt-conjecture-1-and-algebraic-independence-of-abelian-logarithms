import JQTowerGroups
namespace Q484.HeightGrid
theorem towerGroupedRankBudget60 {I D F : Type} [Fintype I] [DecidableEq I]
    [Fintype D] [Field F] (r : ℝ) (hr : 8 ≤ r) (N c : ℕ)
    (idx : I ≃ Σ j : Fin (N / ⌈r^60⌉₊), Fin (towerBlockLength N ⌈r^60⌉₊ j) × D)
    (U : Matrix I I F)
    (h : (1 - U).rank ≤ ∑ _ : Fin (N / ⌈r^60⌉₊), c * Fintype.card D) :
    ((1 - U).rank : ℝ) * r^60 ≤ (Fintype.card I : ℝ) * (c : ℝ) := by
  have hp : 0 < r := by linarith
  have hl : r^60 ≤ (⌈r^60⌉₊ : ℝ) := Nat.le_ceil _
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
end Q484.HeightGrid
