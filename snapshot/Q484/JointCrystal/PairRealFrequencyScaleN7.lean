import Q484.JointCrystal.PairWindowSlotN7
import Q484.JointCrystal.PairRealFrequencyCostN7

namespace Q484.JointCrystal
open Q484.Scales

theorem pairRealFrequencyScaleN7 {level r d m cut J H b a : ℕ} {P A T C : ℝ}
    (hd : 0 < d) (hm : 2 ≤ (m:ℝ)) (hl : 0 < cut) (hc : cut ≤ m^2)
    (hC : 1 ≤ C) (hpoly : C ≤ (m:ℝ)^a)
    (hr : 2 ≤ smoothR level) (hp : 1 ≤ P * smoothR level ^ A)
    (hs : (16:ℝ) * ((d * (2*r) * ⌈X level ^ 3⌉₊ : ℕ) : ℝ) ≤ smoothR level)
    (hh : H * Real.log 2 ≤ P * smoothR level ^ A)
    (hj : ((a:ℝ)+5) * ((J:ℝ)+d) * Real.log m ≤ P * smoothR level ^ A)
    (ht : A+2+3 ≤ T) (hb : ⌈P * smoothR level ^ T⌉₊ ≤ b) :
    let n := Fintype.card (Fin (2*r) × Fin ⌈X level ^ 3⌉₊)
    let U := P * smoothR level ^ (A+1)
    (n:ℝ) * U ≤ P * smoothR level ^ (A+2) * Real.log 2 ∧
    (n:ℝ) * (U+2) ≤ P * smoothR level ^ (A+2) ∧
    (2:ℝ)^H * (C * (2 * cut))^J * (4 * (cut:ℝ) + 1)^d ≤ 2^b ∧
    (d:ℝ) * Real.log (2 * (m:ℝ)^2 + 1) + H * Real.log 2 +
      J * Real.log (1 + C * (m:ℝ)^2) ≤ U := by
  intro n U
  have hr0 : 0 < smoothR level := by linarith
  have hn : 16 * (n:ℝ) ≤ smoothR level := by
    simp only [n, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_assoc d] at hs
    exact le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ hd)) (by norm_num)) hs
  have hu : 2 * (P * smoothR level ^ A) ≤ U := by
    unfold U
    rw [Real.rpow_add hr0, Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ P * smoothR level ^ A by linarith)]
  have hu2 : 2 ≤ U := by linarith
  have he : P * smoothR level ^ (A+2) = U * smoothR level := by
    unfold U
    rw [show A+2 = A+1+1 by ring, Real.rpow_add hr0 (A+1) 1, Real.rpow_one, mul_assoc]
  have hlo : (1:ℝ)/2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1 <;> norm_num
  have hnu := mul_le_mul_of_nonneg_right hn (show 0 ≤ U by linarith)
  have hm2 : 4 ≤ (m:ℝ)^2 := by nlinarith
  have hm5 : 4 * (m:ℝ)^2 + 1 ≤ (m:ℝ)^5 := by
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ (m:ℝ)^4 by positivity),
      sq_nonneg ((m:ℝ)^2 - 2)]
  have hc' : (cut:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hc
  have hC0 : 0 < C := by linarith
  have ha : 2 * (C * (m:ℝ)^2) ≤ (m:ℝ)^(a+3) := by
    rw [pow_succ (m:ℝ) (a+2), pow_add (m:ℝ) a 2]
    linarith only [mul_le_mul_of_nonneg_right hpoly (sq_nonneg (m:ℝ)),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ (m:ℝ)^a * (m:ℝ)^2 by positivity)]
  have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
      (hx' : x ≤ (m:ℝ)^5) (hy' : y ≤ (m:ℝ)^(a+3)) :
      d * Real.log x + H * Real.log 2 + J * Real.log y ≤ U := by
    have h1 := Real.log_le_log hx hx'
    have h2 := Real.log_le_log hy hy'
    rw [Real.log_pow] at h1 h2
    push_cast at h1 h2
    have hw : (d:ℝ)*5 + J*((a:ℝ)+3) ≤ ((a:ℝ)+5)*((J:ℝ)+d) := by
      nlinarith [show 0 ≤ (a:ℝ)*d by positivity]
    linarith only [hu, hh, hj, mul_le_mul_of_nonneg_right hw
      (Real.log_nonneg (show 1 ≤ (m:ℝ) by linarith)),
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) J)]
  refine ⟨?_, ?_, ?_, aux _ _ (by positivity) (by positivity) (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (m:ℝ))])⟩
  · rw [he]
    have h0 : 0 ≤ U * smoothR level := mul_nonneg (by linarith) hr0.le
    linarith only [hnu, h0, mul_le_mul_of_nonneg_left hlo h0]
  · rw [he]
    linarith only [hnu, mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ U by linarith)]
  · have hP : 0 ≤ P := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ P * smoothR level ^ A)
      (by positivity)
    have hUb : U * smoothR level ≤ (b:ℝ) := by
      rw [← he]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith : 1 ≤ smoothR level) (show A+2 ≤ T by linarith)) hP).trans
        (Nat.ceil_le.mp hb)
    have hw := aux (4 * (cut:ℝ) + 1) (C * (2 * cut)) (by positivity) (by positivity)
      (by linarith) (by linarith only [ha, mul_le_mul_of_nonneg_left hc' hC0.le])
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    linarith only [hw, hUb, mul_le_mul_of_nonneg_left hr (show 0 ≤ U by linarith),
      mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) b)]

#print axioms pairRealFrequencyScaleN7
end Q484.JointCrystal
