import Q484.FourierCut.JetScale

namespace Q484.QuantTheta
open Filter Q484.FourierCut Q484.Scales

set_option maxHeartbeats 1200000

theorem receiveWidth {m deg : ℕ → ℕ} (scale : PaperScale m deg)
    {power : ℕ} (hp : 2 ≤ power) {α T : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T)
    (d₀ k b : ℕ) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let N := m j ^ power
      let prec := precision α (m j) (deg j)
      let s := ((d₀+7+2+6:ℕ):ℝ) + 1
      let ℓ := ⌈prec * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
      0 < ℓ ∧ 1 ≤ R ∧ ℓ * ⌊R⌋₊ ^ 40 ≤ N ∧ ℓ ≤ m j ^ 2 ∧
      ((3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤
        prec * R ^ (s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1 + 45) := by
  filter_upwards [jet_chart_scale scale hα
      (show 0 ≤ ((d₀+7+2+6:ℕ):ℝ) + 1 by positivity) hT
      (show 0 ≤ (b:ℝ)+1 by positivity) hp 0 0 k,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 6),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1)] with j hc hr hm hd
  intro R N prec s ℓ
  have h6 : 6 ≤ R := hr
  have h1 : 1 ≤ R := by linarith
  have hR : 0 < R := by linarith
  have hprec : 1 ≤ prec := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have h0 : 0 < prec := zero_lt_one.trans_le hprec
  have hh := hc 0 0 1 (R ^ ((b:ℝ)+1))⁻¹ (R ^ ((b:ℝ)+1))⁻¹
    (show ((0 : ℕ) : ℝ) ≤ prec * R ^ s by positivity) (Nat.zero_le _)
    le_rfl (by simp) le_rfl le_rfl
  refine ⟨hh.1, h1, hh.2.2.1, hh.2.2.2.1, ?_⟩
  let u := s + T + (k : ℝ) + 70 + ((b:ℝ)+1) + 1
  have hu : 1 ≤ prec * R ^ u :=
    one_le_mul_of_one_le_of_one_le hprec (Real.one_le_rpow h1 (by unfold u s; positivity))
  have hl : (ℓ : ℝ) ≤ 2 * (prec * R ^ u) := by
    refine (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans ?_
    linarith
  have hf := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hR.le) 40
  have h5 : 6 ≤ R ^ 5 := h6.trans (le_self_pow₀ h1 (by decide : (5:ℕ) ≠ 0))
  push_cast
  calc
    _ ≤ 3 * (2 * (prec * R ^ u) * R ^ 40) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hl hf (by positivity) (by positivity)) (by norm_num)
    _ = 6 * (prec * R ^ u * R ^ 40) := by ring
    _ ≤ R ^ 5 * (prec * R ^ u * R ^ 40) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = prec * R ^ (u + 45) := by
      rw [Real.rpow_add hR u 45, Real.rpow_ofNat]
      ring

end Q484.QuantTheta
