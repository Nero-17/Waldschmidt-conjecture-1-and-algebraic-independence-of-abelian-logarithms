import JPNRankRank

namespace Q484.TraceNext

/-- Choose the exponent before the level, place and sample. -/
theorem finiteTier_common_exponent (a b c d e : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R P w C q t logNorm logField maxNorm count : ℝ,
    2 ≤ R → 0 < P → R ^ (-C) ≤ w → 0 ≤ t → 0 ≤ maxNorm → 0 ≤ count →
    q ≤ P * R ^ a → t * logNorm ≤ P * R ^ b → logField ≤ P * R ^ c →
    t * Real.logb 2 (2 + maxNorm) ≤ P * R ^ d →
    Real.logb 2 (2 + count) ≤ P * R ^ e →
    q + t * logNorm + logField + t * Real.logb 2 (2 + maxNorm) +
      Real.logb 2 (2 + count) ≤ P * R ^ (B - 1) ∧
    q + t * logNorm + logField <
      w * (P * R ^ (B + C + 2)) + (1 - w) * (-(P * R ^ B)) := by
  let m := max 0 (max a (max b (max c (max d e))))
  have hm : 0 ≤ m := le_max_left _ _
  refine ⟨m + 4, by linarith, ?_⟩
  intro R P w C q t logNorm logField maxNorm count hR hP hw ht hn hc h₁ h₂ h₃ h₄ h₅
  have hmono (x : ℝ) (hx : x ≤ m) : P * R ^ x ≤ P * R ^ m :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hx) hP.le
  have h₁' := h₁.trans (hmono a (by simp [m, le_max_iff]))
  have h₂' := h₂.trans (hmono b (by simp [m, le_max_iff]))
  have h₃' := h₃.trans (hmono c (by simp [m, le_max_iff]))
  have h₄' := h₄.trans (hmono d (by simp [m, le_max_iff]))
  have h₅' := h₅.trans (hmono e (by simp [m, le_max_iff]))
  have h8 : (5 : ℝ) ≤ R ^ (3 : ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hR 3
    norm_num [Real.rpow_ofNat] at h ⊢
    linarith
  have hsum : q + t * logNorm + logField + t * Real.logb 2 (2 + maxNorm) +
      Real.logb 2 (2 + count) ≤ P * R ^ (m + 4 - 1) := by
    rw [show m + 4 - 1 = m + 3 by ring, Real.rpow_add (by linarith : 0 < R)]
    have hp := mul_pos hP (Real.rpow_pos_of_pos (by linarith : 0 < R) m)
    linarith only [h₁', h₂', h₃', h₄', h₅', mul_le_mul_of_nonneg_left h8 hp.le]
  exact ⟨hsum, finiteTier_FW_threshold hR hP hw ht hn hc hsum⟩

end Q484.TraceNext

