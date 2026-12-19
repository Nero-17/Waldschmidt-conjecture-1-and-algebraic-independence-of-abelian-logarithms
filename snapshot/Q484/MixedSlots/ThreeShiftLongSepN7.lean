import Q484.MixedSlots.ThreeShiftLongBallN7

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 2500000

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K)
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h₃ : ‖W.a₃‖ ≤ 1)
    (h₄ : ‖W.a₄‖ ≤ 1) (h₆ : ‖W.a₆‖ ≤ 1)

include h₁ h₂ h₃ h₄ h₆ in
theorem threeShiftLongLargeXN7 (x y : K) (he : W.Equation x y)
    (hy : 1 < ‖y‖) : 1 < ‖x‖ := by
  by_contra! hx
  have add {a b : K} (ha : ‖a‖ ≤ ‖y‖) (hb : ‖b‖ ≤ ‖y‖) : ‖a+b‖ ≤ ‖y‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  have sub {a b : K} (ha : ‖a‖ ≤ ‖y‖) (hb : ‖b‖ ≤ ‖y‖) : ‖a-b‖ ≤ ‖y‖ := by
    rw [sub_eq_add_neg]
    exact add ha (by rwa [norm_neg])
  have hp (i : ℕ) : ‖x^i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have mul {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ ‖y‖) : ‖a*b‖ ≤ ‖y‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb
  have hxy : ‖W.a₁*x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans hx
  have heq : y^2 = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ - W.a₃*y - W.a₁*x*y := by
    linear_combination (equation_iff _ _).mp he
  have h : ‖y^2‖ ≤ ‖y‖ := by
    rw [heq]
    exact sub (sub (add (add (add ((hp 3).trans hy.le) (mul h₂ ((hp 2).trans hy.le)))
      (mul h₄ (hx.trans hy.le))) (h₆.trans hy.le)) (mul h₃ le_rfl)) (mul hxy le_rfl)
  rw [norm_pow, sq] at h
  exact (not_lt_of_ge h) (lt_mul_of_one_lt_right (zero_lt_one.trans hy) hy)

include h₁ h₂ h₃ h₄ h₆ in
theorem threeShiftLongSepN7 {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (hN : r < ‖(N:K)‖)
    (P Q : W.Point) (hp : threeShiftLongDiskN7 W r P) (hq : threeShiftLongDiskN7 W r Q)
    (kill : N • (P-Q) = 0) : P = Q := by
  have hr1 := hN.trans_le (IsUltrametricDist.norm_natCast_le_one K N)
  have hd : threeShiftLongDiskN7 W r (P-Q) := by
    rw [sub_eq_add_neg]
    exact threeShiftLongAddN7 W h₁ h₂ h₃ h₄ h₆ hr hr1 P (-Q) hp
      (threeShiftLongNegN7 W h₁ h₃ hr hr1 Q hq)
  apply sub_eq_zero.mp
  generalize P-Q = S at kill hd ⊢
  rcases hd with h | ⟨hy, hw, hz⟩
  · exact h
  by_contra hne
  let x := affineCoords W S false
  let y := affineCoords W S true
  have he : W.Equation x y := by
    cases S with
    | zero => exact (hne rfl).elim
    | some _ _ h => exact h.1
  have hy1 : 1 < ‖y‖ := by
    have hw1 : ‖1 / y‖ < 1 := hw.trans_lt (pow_lt_one₀ hr hr1 (by decide))
    rw [norm_div, norm_one, div_lt_iff₀ (norm_pos_iff.mpr hy), one_mul] at hw1
    exact hw1
  have hx := threeShiftLongLargeXN7 W h₁ h₂ h₃ h₄ h₆ x y he hy1
  obtain ⟨_,_,_,_,hxz⟩ := long_ball_norm W h₁ h₂ h₃ h₄ h₆ x y he hx
  have hn := hr.trans_lt hN
  have bound := torsion_long_bound W h₁ h₂ h₃ h₄ h₆ S hne N kill (norm_pos_iff.mp hn)
  have hle : ‖x‖ * ‖(N:K)‖^2 ≤ 1 := (le_div_iff₀ (pow_pos hn 2)).mp bound
  have hlt : ‖x‖ * ‖x/y‖^2 < ‖x‖ * ‖(N:K)‖^2 :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (hz.trans_lt hN) (norm_nonneg _) (by decide))
      (zero_lt_one.trans hx)
  exact (not_lt_of_ge (hle.trans hxz.ge)) hlt

#print axioms threeShiftLongSepN7
end Q484.MixedSlots
