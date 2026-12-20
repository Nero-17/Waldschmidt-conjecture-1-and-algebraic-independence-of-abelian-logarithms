import JLTowerT

namespace Q484.CompareFull.Split

theorem towerCommonCorrectionAtLargeScale {I W F : Type} [Fintype I] [DecidableEq I]
    [Field F] (C : Matrix I I F) (order : W → Equiv.Perm I)
    (r K : ℝ) (c : ℕ) (hr : max (max 8 K) (6 + 2 * (c : ℝ)) ≤ r)
    (common : ((1-C).rank : ℝ) * r^60 ≤ (Fintype.card I : ℝ) * K) :
    2 + 2 * (c : ℝ) + 4 * ((1 : ℕ) : ℝ) ≤ r ∧
    ∀ v, ((1 - Matrix.reindex (order v) (order v) C).rank : ℝ) * r^31 ≤
      (Fintype.card I : ℝ) * (2 * ((1 : ℕ) : ℝ)) := by
  obtain ⟨h, hc⟩ := max_le_iff.mp hr
  obtain ⟨hr8, hK⟩ := max_le_iff.mp h
  constructor
  · push_cast
    linarith
  · apply towerCommonCorrectionBudget C order r hr8 1 K common
    have hpow : r ≤ r^29 := by
      simpa using (pow_le_pow_right₀ (show 1 ≤ r by linarith) (show 1 ≤ (29 : ℕ) by decide))
    push_cast
    linarith

end Q484.CompareFull.Split
