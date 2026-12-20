import Q484.SingleCrystal.ChainWideOrder
import Q484.HeightComplex.FamilyPoint
import Q484.HeightComplex.FamilyHeight

namespace Q484.Height
open Filter Q484.Scales

theorem wide_point_jet {k m : ℕ} (hj0 : ((wideJet k m : ℕ):ℝ) ≤ (m:ℝ)*smoothR m^(k+66))  {V : ℝ} {T b v : ℕ}
    (hm : 1 ≤ m) (hR : 4 ≤ smoothR m) (hb : max T ((k+66)+v) + 1 ≤ b)
    (hv : 1 ≤ V) (hV : V ≤ (2:ℝ)^(smoothR m ^ v : ℝ)) :
    (1/2:ℝ)^⌈(m:ℝ)*smoothR m^b⌉₊ * V^(wideJet k m) ≤
      (2:ℝ)^(-((m:ℝ)*smoothR m^T)) := by
  let R := smoothR m
  have hr : 1 ≤ R := by unfold R; linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj : ((wideJet k m):ℝ) ≤ 2*(m:ℝ)*R^(k+66) := by
    exact hj0.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by norm_num))
  apply family_point_error (zero_le_one.trans hv) hV
  refine le_trans ?_ (Nat.le_ceil _)
  let j := max T ((k+66)+v)
  calc
    _ ≤ (m:ℝ)*R^j + R^v * (2*(m:ℝ)*R^(k+66)) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_left _ _))
        (by positivity)) (mul_le_mul_of_nonneg_left hj (by positivity))
    _ = (m:ℝ)*R^j + 2*(m:ℝ)*R^((k+66)+v) := by rw [pow_add]; ring
    _ ≤ (m:ℝ)*R^j + 2*(m:ℝ)*R^j :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_right _ _))
        (by positivity))
    _ = (m:ℝ)*R^j * 3 := by ring
    _ ≤ (m:ℝ)*R^j * R := mul_le_mul_of_nonneg_left (by unfold R; linarith) (by positivity)
    _ = (m:ℝ)*R^(j+1) := by rw [pow_succ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hb) (by positivity)

/-- The precision and common height exponent are fixed before the
subsequent choice of the jet budget exponent. -/
theorem wide_point_eventually (k n p T b : ℕ) (hb : max T (k+66+2) + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let t := ⌈(m:ℝ)*R^b⌉₊
    let M := ⌈(m:ℝ)*R^(b+2)⌉₊
    ∀ (L : ℕ) (V G : ℝ), (L:ℝ) ≤ (m:ℝ)*R^b → 1 ≤ V → V ≤ (m:ℝ)^p →
      G ≤ (m:ℝ)*R^(b+6) →
      (n+4)*L+t+1 ≤ M ∧
      (1/2:ℝ)^t * V^(wideJet k m) ≤ (2:ℝ)^(-((m:ℝ)*R^T)) ∧
      (familyBits m M:ℝ) ≤ (m:ℝ)*R^(b+6) ∧
      G + familyBits m M * Real.log 2 ≤ (m:ℝ)*R^(b+7) := by
  filter_upwards [Q484.PositiveSection.letterJetPower (k+65) (k+66) le_rfl, eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop ((n:ℝ)+4)),
    family_point_poly p, Q484.PositiveSection.letterLogSmooth] with m hj0 hm hn hp hl
  intro R t M L V G hL hv hV hG
  have hr : 4 ≤ smoothR m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨family_point_truncation hm hn hL,
    wide_point_jet (k:=k) (v := 2) hj0 hm hr hb hv (hV.trans hp),
    family_bits_bound hm hr hl, family_height_bound hm hr hl hG⟩

end Q484.Height
