import Q484.MixedSlots.ThreeShiftLongSepN7

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal WeierstrassCurve.Affine

theorem threeShiftLongOutsideN7 {K : Type} [NormedField K] [IsUltrametricDist K]
    [CharZero K] [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (P : W.Point)
    (hout : ¬ threeShiftLongDiskN7 W r P) :
    P ≠ 0 ∧ ‖affineCoords W P false‖ ≤ 1 / r^2 ∧
      ‖affineCoords W P true‖ ≤ 1 / r^3 := by
  refine ⟨fun h => hout (Or.inl h), ?_⟩
  cases P with
  | zero => exact (hout (Or.inl rfl)).elim
  | some x y h =>
    change ‖x‖ ≤ 1 / r^2 ∧ ‖y‖ ≤ 1 / r^3
    rw [le_div_iff₀ (pow_pos hr 2), le_div_iff₀ (pow_pos hr 3)]
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · have hy : ‖y‖ ≤ 1 := le_of_not_gt fun hy =>
        (not_lt_of_ge hx) (threeShiftLongLargeXN7 W h₁ h₂ h₃ h₄ h₆ x y h.1 hy)
      exact ⟨(mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans hx,
        (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1)).trans hy⟩
    obtain ⟨hy,_,_,hw,hz⟩ := long_ball_norm W h₁ h₂ h₃ h₄ h₆ x y h.1 hx
    have ht : r ≤ ‖x/y‖ := le_of_not_gt fun e =>
      hout (Or.inr ⟨hy, hw.le.trans (pow_le_pow_left₀ (norm_nonneg _) e.le 3), e.le⟩)
    refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le ht 2)
      (norm_nonneg x)).trans hz.le, ?_⟩
    have he : r^3 ≤ ‖1/y‖ := (pow_le_pow_left₀ hr.le ht 3).trans hw.ge
    rw [norm_div, norm_one, le_div_iff₀ (norm_pos_iff.mpr hy), mul_comm] at he
    exact he

#print axioms threeShiftLongOutsideN7
end Q484.MixedSlots
