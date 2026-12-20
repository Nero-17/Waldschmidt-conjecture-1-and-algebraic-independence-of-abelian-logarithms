import Q484.Scales.PaperDefs

namespace Q484.Mixed
open Q484.Scales
set_option maxHeartbeats 1200000

theorem chosenPureReceive {bits d J p m w : ℕ} {R H δ : ℝ}
    (hR : 5 ≤ R) (hδ : 0 < δ)
    (hb : (bits:ℝ) ≤ m * R^w) (hd : (d:ℝ) ≤ m * R^w) (hj : (J:ℝ) ≤ m * R^w)
    (hh : H ≤ (2:ℝ)^R) (hi : δ⁻¹ ≤ (2:ℝ)^R) (hp : (p:ℝ) ≤ (2:ℝ)^R) :
    (2:ℝ)^bits * (max 1 H)^d / δ^J * (p:ℝ)^(2*J) ≤ (2:ℝ)^((m:ℝ)*R^(w+2)) := by
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hW : 1 ≤ R^w := one_le_pow₀ hR1
  have hW0 : 0 ≤ R^w := by positivity
  have hbase : 1 ≤ (2:ℝ)^R := Real.one_le_rpow (by norm_num) hR0
  have hH := max_le hbase hh
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ (2:ℝ)^bits * ((2:ℝ)^R)^d * ((2:ℝ)^R)^J * ((2:ℝ)^R)^(2*J) := by
      gcongr
    _ = (2:ℝ)^((bits:ℝ) + R*d + R*J + R*(2*J)) := by
      rw [show (2:ℝ) * J = ((2*J:ℕ) : ℝ) by norm_cast]
      simp only [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have h₁ := mul_le_mul_of_nonneg_left hd hR0
      have h₂ := mul_le_mul_of_nonneg_left hj hR0
      have h₃ := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ (m:ℝ)*R^w by positivity)
      have h₄ := mul_le_mul_of_nonneg_left hR (show 0 ≤ (m:ℝ)*R^w*R by positivity)
      rw [pow_succ,pow_succ R w]
      linarith

theorem chosenPureFixed {bits p m w d₀ : ℕ} {H δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hw : d₀+3 ≤ w) (hw' : 41 ≤ w) :
    let R := smoothR m
    5 ≤ R → H ≤ (2:ℝ)^R → δ⁻¹ ≤ (2:ℝ)^R → (p:ℝ) ≤ (2:ℝ)^R →
    (bits:ℝ) ≤ m * R^(d₀+3) →
    (2:ℝ)^bits * (max 1 H)^⌊(m:ℝ)*R^(d₀+3)⌋₊ / δ^(jetOrder m) *
      (p:ℝ)^(2*jetOrder m) ≤ (2:ℝ)^((m:ℝ)*R^(w+2)) := by
  intro R hR hh hi hp hb
  have hr : 1 ≤ R := by linarith
  have hr' : 0 ≤ R := by linarith
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hw) (Nat.cast_nonneg (α:=ℝ) m)
  apply chosenPureReceive hR hδ (hb.trans hpow) ((Nat.floor_le (by positivity)).trans hpow) _
    hh hi hp
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ (n:=40) hr)
  have h₂ := mul_le_mul_of_nonneg_left hR (show 0 ≤ (m:ℝ)*R^40 by positivity)
  change (⌈(m:ℝ)*R^40⌉₊ : ℝ) ≤ (m:ℝ)*R^w
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hw') (Nat.cast_nonneg (α:=ℝ) m)))
  rw [pow_succ R 40]
  linarith

theorem chosenPureLog {bits p m w d₀ : ℕ} {H δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hw : d₀+3 ≤ w) (hw' : 41 ≤ w) :
    let R := smoothR m
    let J := jetOrder m
    let A := (2:ℝ)^bits * (max 1 H)^⌊(m:ℝ)*R^(d₀+3)⌋₊ / δ^J * (p:ℝ)^J
    let B := (p:ℝ)
    5 ≤ R → H ≤ (2:ℝ)^R → δ⁻¹ ≤ (2:ℝ)^R → (p:ℝ) ≤ (2:ℝ)^R →
    (bits:ℝ) ≤ m * R^(d₀+3) →
    Real.logb 2 (max 1 (A * B^J)) ≤ (m:ℝ)*R^(w+2) := by
  intro R J A B hR hh hi hp hb
  have hr : 0 ≤ R := by linarith
  have hab : A * B^J ≤ (2:ℝ)^((m:ℝ)*R^(w+2)) := by
    unfold A B
    rw [mul_assoc,← pow_add,← two_mul]
    exact chosenPureFixed hm hδ hw hw' hR hh hi hp hb
  have hh' : max 1 (A * B^J) ≤ (2:ℝ)^((m:ℝ)*R^(w+2)) := max_le (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by positivity)) hab
  have ht := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hh'
  rw [Real.log_rpow (by norm_num)] at ht
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr ht

#print axioms chosenPureLog
end Q484.Mixed

