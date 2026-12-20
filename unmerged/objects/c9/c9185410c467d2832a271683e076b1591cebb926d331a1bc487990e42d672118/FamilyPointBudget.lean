import Q484.HeightComplex.FamilyPoint
import Q484.HeightComplex.FamilyHeight

namespace Q484.Height
open Filter Q484.Scales

/-- The precision and common height exponent are fixed before the
subsequent choice of the jet budget exponent. -/
theorem family_point_eventually (n p T b : ℕ) (hb : max T 42 + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let t := ⌈(m:ℝ)*R^b⌉₊
    let M := ⌈(m:ℝ)*R^(b+2)⌉₊
    ∀ (L : ℕ) (V G : ℝ), (L:ℝ) ≤ (m:ℝ)*R^b → 1 ≤ V → V ≤ (m:ℝ)^p →
      G ≤ (m:ℝ)*R^(b+6) →
      (n+4)*L+t+1 ≤ M ∧
      (1/2:ℝ)^t * V^jetOrder m ≤ (2:ℝ)^(-((m:ℝ)*R^T)) ∧
      (familyBits m M:ℝ) ≤ (m:ℝ)*R^(b+6) ∧
      G + familyBits m M * Real.log 2 ≤ (m:ℝ)*R^(b+7) := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop ((n:ℝ)+4)),
    family_point_poly p, Q484.PositiveSection.letterLogSmooth] with m hm hn hp hl
  intro R t M L V G hL hv hV hG
  have hr : 4 ≤ smoothR m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨family_point_truncation hm hn hL,
    family_point_jet (v := 2) hm hr hb hv (hV.trans hp),
    family_bits_bound hm hr hl, family_height_bound hm hr hl hG⟩

end Q484.Height
