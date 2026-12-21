import Mathlib

namespace Q484.Signed

theorem cm_entry_irr (p : ℕ) [Fact p.Prime] (a : ℤ) (ha : (p : ℤ) ∣ a) :
    ∀ t : ℚ_[p], t ^ 2 - (a : ℚ_[p]) / p * t + 1 / (p : ℚ_[p]) ≠ 0 := by
  obtain ⟨b, rfl⟩ := ha
  intro t h
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpr : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hp] at h
  have he : t * ((b : ℚ_[p]) - t) = 1 / (p : ℚ_[p]) := by linear_combination -h
  have hn := congrArg norm he
  rw [norm_mul, one_div, norm_inv, Padic.norm_p, inv_inv] at hn
  have hb := IsUltrametricDist.norm_intCast_le_one ℚ_[p] b
  have ht : 1 < ‖t‖ := by
    by_contra! ht
    have hs : ‖(b : ℚ_[p]) - t‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hb (by simpa only [norm_neg] using ht))
    apply hpr.not_ge
    rw [← hn]
    exact mul_le_one₀ ht (norm_nonneg _) hs
  have ht0 : t ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one ht)
  have hlarge : (p : ℝ) ≤ ‖t‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation ht0] at ht ⊢
    have hv : 1 ≤ -t.valuation := by
      by_contra! hv
      have hle : -t.valuation ≤ 0 := by omega
      have hpow := zpow_le_zpow_right₀ hpr.le hle
      rw [zpow_zero] at hpow
      exact ht.not_ge hpow
    simpa only [zpow_one] using zpow_le_zpow_right₀ hpr.le hv
  have hs : 1 < ‖(b : ℚ_[p]) - t‖ := by
    by_contra! hs
    have hu := IsUltrametricDist.norm_add_le_max (b : ℚ_[p]) (-((b : ℚ_[p]) - t))
    rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at hu
    exact ht.not_ge (hu.trans (max_le hb hs))
  exact (lt_irrefl (p : ℝ)) (calc
    (p : ℝ) ≤ ‖t‖ := hlarge
    _ < ‖t‖ * ‖(b : ℚ_[p]) - t‖ := lt_mul_of_one_lt_right (norm_pos_iff.mpr ht0) hs
    _ = p := hn)

end Q484.Signed

