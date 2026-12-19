import Q484.QuantFull.TowerSide
import Q484.Scales.Absorption

namespace Q484.MixedSlots
open Filter Q484.Scales Q484.QuantTheta

theorem threeShiftCapsN6 {m D : ℕ → ℕ} {k : ℕ} {α s : ℝ}
    (scale : PaperScale m D) (hk : 2 ≤ k) (ha : 0 ≤ α) (hs : 0 ≤ s) (c : ℕ) :
    ∀ᶠ i in atTop,
      let P := precision α (m i) (D i)
      let R := smoothR (m i)
      let ℓ := ⌈P * R^s⌉₊
      0 < ℓ ∧ 1 ≤ R ∧ ℓ * ⌊R⌋₊^40 ≤ m i ^ k ∧ 2 + 2*(c:ℝ) ≤ R ∧
      ∀ C₀ : ℝ, s + 41 ≤ C₀ → ((3 * (ℓ * ⌊R⌋₊^40) : ℕ) : ℝ) ≤ P * R^C₀ := by
  filter_upwards [eventualTowerSide scale ha hs, scale.precision_square α (s+41),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (2 + 2*(c:ℝ)))]
    with i hw hsq hm hc
  intro P R ℓ
  obtain ⟨hp,hr,side⟩ := hw
  refine ⟨Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one
    (one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hr hs))), hr, ?_, hc, side⟩
  have h : ((3 * (ℓ * ⌊R⌋₊^40) : ℕ) : ℝ) ≤ (m i:ℝ)^2 :=
    (side (s+41) le_rfl).trans hsq
  have h' : 3 * (ℓ * ⌊R⌋₊^40) ≤ m i ^ 2 := by exact_mod_cast h
  apply le_trans _ (Nat.pow_le_pow_right hm hk)
  omega

#print axioms threeShiftCapsN6
end Q484.MixedSlots
