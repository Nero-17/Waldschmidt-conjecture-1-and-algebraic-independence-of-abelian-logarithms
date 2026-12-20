import Q484.HeightComplex.FamilyBits
import Q484.PositiveSection.LetterAbsorb

namespace Q484.Height
open Filter Q484.Scales
set_option maxHeartbeats 2200000

theorem family_bits_bound {m b : ℕ}
    (hm : 1 ≤ m) (hr : 4 ≤ smoothR m) (hl : Real.log (m:ℝ) ≤ smoothR m) :
    (familyBits m ⌈(m:ℝ)*smoothR m^(b+2)⌉₊ : ℝ) ≤
      (m:ℝ)*smoothR m^(b+6) := by
  let R := smoothR m
  have hR : 4 ≤ R := hr
  have hR' : 1 ≤ R := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hx : 1 ≤ (m:ℝ)*R^(b+2) := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hR')
  have hc : (⌈(m:ℝ)*R^(b+2)⌉₊ : ℝ) ≤ 2*((m:ℝ)*R^(b+2)) := by
    have ht : (⌈(m:ℝ)*R^(b+2)⌉₊ : ℝ) < (m:ℝ)*R^(b+2)+1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [hx, ht]
  have hl' : Real.log (2*(m:ℝ)) ≤ 2*R := by
    rw [Real.log_mul (by norm_num) hp.ne']
    change Real.log (m:ℝ) ≤ R at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hs := pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 2*(m:ℝ))) hl' 2
  have hy : 1 ≤ (m:ℝ)*R^(b+2)*R^2 :=
    one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hR')
  unfold familyBits
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  calc
    _ ≤ 2*((m:ℝ)*R^(b+2)) * (2*R)^2 + 1 :=
      add_le_add (mul_le_mul hc hs (by positivity) (by positivity)) le_rfl
    _ ≤ (m:ℝ)*R^(b+2)*R^2 * 9 := by linarith only [hy]
    _ ≤ (m:ℝ)*R^(b+2)*R^2 * R^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = (m:ℝ)*R^(b+6) := by ring

theorem family_height_bound {m b : ℕ} {G : ℝ}
    (hm : 1 ≤ m) (hr : 4 ≤ smoothR m) (hl : Real.log (m:ℝ) ≤ smoothR m)
    (hG : G ≤ (m:ℝ)*smoothR m^(b+6)) :
    G + familyBits m ⌈(m:ℝ)*smoothR m^(b+2)⌉₊ * Real.log 2 ≤
      (m:ℝ)*smoothR m^(b+7) := by
  have hb := family_bits_bound (b := b) hm hr hl
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (add_le_add hG (mul_le_mul hb h₂ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    (by have := smoothR_pos m; positivity))).trans ?_
  rw [show b+7 = b+6+1 by omega, pow_succ _ (b+6), ← mul_assoc, mul_one, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith) (by have := smoothR_pos m; positivity)

theorem family_height_eventually (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ G : ℝ, G ≤ (m:ℝ)*smoothR m^(b+6) →
      G + familyBits m ⌈(m:ℝ)*smoothR m^(b+2)⌉₊ * Real.log 2 ≤
        (m:ℝ)*smoothR m^(b+7) := by
  filter_upwards [eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 4),
    Q484.PositiveSection.letterLogSmooth] with m hm hr hl
  exact fun _ hG => family_height_bound hm hr hl hG

end Q484.Height
