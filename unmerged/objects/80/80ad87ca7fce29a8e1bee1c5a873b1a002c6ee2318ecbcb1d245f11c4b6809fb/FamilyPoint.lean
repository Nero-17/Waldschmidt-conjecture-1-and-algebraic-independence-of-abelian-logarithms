import Q484.HeightComplex.FamilyBits
import Q484.PositiveSection.LetterAbsorb

namespace Q484.Height
open Q484.Scales Filter
set_option maxHeartbeats 1600000

theorem family_point_error {V : ℝ} {J t : ℕ} {a s : ℝ}
    (hv : 0 ≤ V) (hV : V ≤ (2 : ℝ)^a) (ht : s + a * J ≤ (t : ℝ)) :
    (1/2 : ℝ)^t * V^J ≤ (2:ℝ)^(-s) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hV J) (by positivity :
    0 ≤ (1/2 : ℝ)^t)).trans ?_
  rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem family_point_jet {V : ℝ} {m T b v : ℕ}
    (hm : 1 ≤ m) (hR : 4 ≤ smoothR m) (hb : max T (40+v) + 1 ≤ b)
    (hv : 1 ≤ V) (hV : V ≤ (2:ℝ)^(smoothR m ^ v : ℝ)) :
    (1/2:ℝ)^⌈(m:ℝ)*smoothR m^b⌉₊ * V^jetOrder m ≤
      (2:ℝ)^(-((m:ℝ)*smoothR m^T)) := by
  let R := smoothR m
  have hr : 1 ≤ R := by unfold R; linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hj : (jetOrder m:ℝ) ≤ 2*(m:ℝ)*R^40 := by
    have he : (jetOrder m:ℝ) < (m:ℝ)*R^40 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hr (n := 40))]
  apply family_point_error (zero_le_one.trans hv) hV
  refine le_trans ?_ (Nat.le_ceil _)
  let k := max T (40+v)
  calc
    _ ≤ (m:ℝ)*R^k + R^v * (2*(m:ℝ)*R^40) :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_left _ _))
        (by positivity)) (mul_le_mul_of_nonneg_left hj (by positivity))
    _ = (m:ℝ)*R^k + 2*(m:ℝ)*R^(40+v) := by rw [pow_add]; ring
    _ ≤ (m:ℝ)*R^k + 2*(m:ℝ)*R^k :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (le_max_right _ _))
        (by positivity))
    _ = (m:ℝ)*R^k * 3 := by ring
    _ ≤ (m:ℝ)*R^k * R := mul_le_mul_of_nonneg_left (by unfold R; linarith) (by positivity)
    _ = (m:ℝ)*R^(k+1) := by rw [pow_succ, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hb) (by positivity)

theorem family_point_truncation {m n b L : ℕ} (hm : 1 ≤ m)
    (hn : (n:ℝ)+4 ≤ smoothR m) (hL : (L:ℝ) ≤ (m:ℝ)*smoothR m^b) :
    (n+4)*L + ⌈(m:ℝ)*smoothR m^b⌉₊ + 1 ≤ ⌈(m:ℝ)*smoothR m^(b+2)⌉₊ := by
  let R := smoothR m
  have hr : 4 ≤ R := by unfold R; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr' : 1 ≤ R := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 1 ≤ (m:ℝ)*R^b := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hr')
  have ht : (⌈(m:ℝ)*R^b⌉₊ : ℝ) < (m:ℝ)*R^b + 1 := Nat.ceil_lt_add_one (by positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  refine le_trans ?_ (Nat.le_ceil _)
  calc
    _ ≤ R * ((m:ℝ)*R^b) + (m:ℝ)*R^b + 2 := by
      have he : ((n:ℝ)+4)*L ≤ R*((m:ℝ)*R^b) := mul_le_mul hn hL (by positivity) (by positivity)
      change ((n:ℝ)+4)*L + (⌈(m:ℝ)*R^b⌉₊ : ℝ) + 1 ≤ _
      linarith only [he, ht]
    _ ≤ (m:ℝ)*R^b * (R+3) := by linarith only [hx]
    _ ≤ (m:ℝ)*R^b * R^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by rw [pow_add, mul_assoc]

theorem family_point_poly (p : ℕ) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^p ≤ (2:ℝ)^(smoothR m ^ 2 : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 1, Q484.PositiveSection.letterLogSmooth,
    smooth_top.eventually (eventually_ge_atTop ((p:ℝ) / Real.log 2))] with m hm hl hp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ) < m := by linarith
  have hr := smoothR_pos m
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow (by norm_num)]
  calc
    _ ≤ (p:ℝ)*smoothR m := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ (smoothR m * Real.log 2)*smoothR m :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ h₂).mp hp) hr.le
    _ = _ := by ring

end Q484.Height


