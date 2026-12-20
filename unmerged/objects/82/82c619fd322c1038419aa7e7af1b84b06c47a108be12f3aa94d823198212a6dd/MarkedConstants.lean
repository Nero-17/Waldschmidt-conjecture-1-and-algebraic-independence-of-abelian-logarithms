import Q484.Scales.Simultaneous

namespace Q484.Height
open Filter Q484.Scales

theorem hpMarkedConstants (T : ℝ) (c : ℕ) :
    let b := max 157 (⌈T⌉₊ + 1)
    let w := b + 7
    154 + 3 ≤ b ∧ max ⌈T⌉₊ 42 + 1 ≤ b ∧
    ∀ᶠ m : ℕ in atTop, ∀ Cdel C₀ u : ℝ,
      1 ≤ Cdel → ((b+211:ℕ):ℝ) ≤ C₀ → ((w+w+180:ℕ):ℝ) ≤ u →
      ((w+154+50:ℕ):ℝ) ≤ C₀ ∧ ((w+w+50+130:ℕ):ℝ) ≤ u ∧
      1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel * smoothR m := by
  intro b w
  have h : 157 ≤ b := le_max_left _ _
  have ht : ⌈T⌉₊ + 1 ≤ b := le_max_right _ _
  refine ⟨h,by omega,?_⟩
  filter_upwards [smooth_top.eventually (eventually_ge_atTop
    (1 + 2 * ((c+2 : ℕ) : ℝ)))] with m hm
  intro Cdel C₀ u hd hc hu
  exact ⟨hc,hu,hm.trans (le_mul_of_one_le_left (smoothR_pos m).le hd)⟩

#print axioms hpMarkedConstants
end Q484.Height
