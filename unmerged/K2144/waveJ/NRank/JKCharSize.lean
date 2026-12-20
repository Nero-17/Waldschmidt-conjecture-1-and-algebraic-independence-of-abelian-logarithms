import JKNRankChar

namespace Q484.PositiveSection

theorem cutoff_tail_eventually (g c : ℕ) {Y η ε : ℝ} (L : ℝ)
    (hY : 0 < Y) (hη : 0 < η) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → ∀ T : ℝ, T ≤ L →
      Y * (M : ℝ)^g * Real.exp (Y * T * (η ^ c)⁻¹) * η⁻¹ *
        (1/2 : ℝ)^M ≤ ε := by
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s : ℝ := 2 * ((g : ℝ) + 1) / Real.log 2
  have hs : 0 < s := by unfold s; positivity
  have he : s * Real.log 2 = 2 * ((g : ℝ) + 1) :=
    div_mul_cancel₀ _ htwo.ne'
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((Real.log Y + (g : ℝ) * Real.log s + Y * L * (η ^ c)⁻¹ -
      Real.log η - Real.log ε) / (Real.log 2 / 2))
  refine ⟨max N 1, ?_⟩
  intro M hM T hT
  have hpos : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < M from lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right N 1).trans hM))
  have hNM : (N : ℝ) ≤ M := by exact_mod_cast (le_max_left N 1).trans hM
  have hconst := (div_lt_iff₀ (half_pos htwo)).mp (hN.trans_le hNM)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hs)
  rw [Real.log_div hpos.ne' hs.ne'] at hlog
  have hlinear : (g : ℝ) * ((M : ℝ) / s) ≤ (M : ℝ) * (Real.log 2 / 2) := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    calc
      _ ≤ ((g : ℝ) + 1) * M := by nlinarith
      _ = (M : ℝ) * (Real.log 2 / 2) * s := by
        linear_combination -(M : ℝ) / 2 * he
  have hbound := mul_le_mul_of_nonneg_left
    (show Real.log M ≤ (M : ℝ) / s + Real.log s by linarith)
    (Nat.cast_nonneg (α := ℝ) g)
  apply cutoff_tail_uniform hY hpos hη hε hT
  linarith

end Q484.PositiveSection
