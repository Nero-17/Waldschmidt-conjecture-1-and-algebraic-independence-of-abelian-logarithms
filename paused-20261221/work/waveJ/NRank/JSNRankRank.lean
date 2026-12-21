import JQNRankRank
namespace Q484.TraceNext
theorem finiteTier_count_growth {D N x y P R e : ℝ}
    (hD : 0 ≤ D) (hN : 0 ≤ N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : D ≤ (2 : ℝ) ^ x) (hn : N ≤ (2 : ℝ) ^ y)
    (hscale : 2 * x + y + 2 ≤ P * R ^ e) :
    Real.logb 2 (2 + D ^ 2 * N) ≤ P * R ^ e := by
  have hprod : D ^ 2 * N ≤ (2 : ℝ) ^ (2 * x + y) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← sq]
    exact mul_le_mul (pow_le_pow_left₀ hD hd 2) hn hN (sq_nonneg _)
  have hone : 1 ≤ (2 : ℝ) ^ (2 * x + y) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hh : 2 + D ^ 2 * N ≤ (2 : ℝ) ^ (2 * x + y + 2) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
    linarith
  unfold Real.logb
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  have h := Real.log_le_log (by positivity) hh
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_right hscale (Real.log_pos (by norm_num)).le)

theorem finiteTier_common_from_count (a b c d e : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R P w C q t logNorm logField maxNorm D N x y : ℝ,
    2 ≤ R → 0 < P → R ^ (-C) ≤ w → 0 ≤ t → 0 ≤ maxNorm →
    0 ≤ D → 0 ≤ N → 0 ≤ x → 0 ≤ y → D ≤ (2 : ℝ) ^ x → N ≤ (2 : ℝ) ^ y →
    2 * x + y + 2 ≤ P * R ^ e →
    q ≤ P * R ^ a → t * logNorm ≤ P * R ^ b → logField ≤ P * R ^ c →
    t * Real.logb 2 (2 + maxNorm) ≤ P * R ^ d →
    q + t * logNorm + logField <
      w * (P * R ^ (B + C + 2)) + (1 - w) * (-(P * R ^ B)) := by
  obtain ⟨B,hB,h⟩ := finiteTier_common_exponent a b c d e
  refine ⟨B,hB,?_⟩
  intro R P w C q t logNorm logField maxNorm D N x y hR hP hw ht hm hD hN hx hy hd hn hs h₁ h₂ h₃ h₄
  exact (h R P w C q t logNorm logField maxNorm (D ^ 2 * N) hR hP hw ht hm
    (by positivity) h₁ h₂ h₃ h₄ (finiteTier_count_growth hD hN hx hy hd hn hs)).2
end Q484.TraceNext
