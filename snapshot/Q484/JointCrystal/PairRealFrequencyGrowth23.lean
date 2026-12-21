import Q484.JointCrystal.PairRealFrequencyScaleN7

namespace Q484.JointCrystal
open Q484.Scales

theorem pairRealFrequencyGrowth23 {level r d m cut J H b a : ℕ} {P B D T C : ℝ}
    (hd : 0 < d) (hm : 2 ≤ (m:ℝ)) (hl : 0 < cut) (hc : cut ≤ m^2)
    (hC : 1 ≤ C) (hpoly : C ≤ (m:ℝ)^a)
    (hr : 2 ≤ smoothR level) (hp : (a:ℝ)+5 ≤ P)
    (hs : (16:ℝ) * ((d * (2*r) * ⌈X level ^ 3⌉₊ : ℕ) : ℝ) ≤ smoothR level)
    (hh : (H:ℝ) ≤ smoothR level ^ (B+D))
    (hj : (J:ℝ)+d ≤ smoothR level ^ B)
    (hm' : Real.log m ≤ smoothR level ^ D)
    (ht : B+D+2+3 ≤ T) (hb : ⌈P * smoothR level ^ T⌉₊ ≤ b) :
    let n := Fintype.card (Fin (2*r) × Fin ⌈X level ^ 3⌉₊)
    let U := P * smoothR level ^ (B+D+1)
    (n:ℝ) * U ≤ P * smoothR level ^ (B+D+2) * Real.log 2 ∧
    (n:ℝ) * (U+2) ≤ P * smoothR level ^ (B+D+2) ∧
    (2:ℝ)^H * (C * (2 * cut))^J * (4 * (cut:ℝ) + 1)^d ≤ 2^b ∧
    (d:ℝ) * Real.log (2 * (m:ℝ)^2 + 1) + H * Real.log 2 +
      J * Real.log (1 + C * (m:ℝ)^2) ≤ U := by
  have hr0 : 0 < smoothR level := by linarith
  have hp1 : 1 ≤ P := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hlog := Real.log_nonneg (show 1 ≤ (m:ℝ) by linarith)
  have hprod : ((a:ℝ)+5) * ((J:ℝ)+d) * Real.log m ≤ P * smoothR level ^ (B+D) := by
    rw [Real.rpow_add hr0 B D, ← mul_assoc P]
    exact mul_le_mul (mul_le_mul hp hj (by positivity) (by linarith)) hm' hlog
      (mul_nonneg (by linarith) (by positivity))
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hB : 1 ≤ smoothR level ^ B := by linarith [Nat.cast_nonneg (α := ℝ) J]
  have hD : (1:ℝ)/2 ≤ smoothR level ^ D := by
    have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2) using 1 <;> norm_num
    exact h2.trans ((Real.log_le_log (by norm_num) hm).trans hm')
  have hbase : 1 ≤ P * smoothR level ^ (B+D) := by
    rw [Real.rpow_add hr0 B D]
    have hP : 2 ≤ P := by linarith [Nat.cast_nonneg (α := ℝ) a]
    linarith only [mul_le_mul hP (mul_le_mul hB hD (by norm_num) (by positivity))
      (by norm_num) (by linarith)]
  have hH : H * Real.log 2 ≤ P * smoothR level ^ (B+D) := by
    rw [mul_comm (H:ℝ)]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
      hh (by positivity) (by linarith)
  exact pairRealFrequencyScaleN7 (r := r) hd hm hl hc hC hpoly hr hbase hs hH hprod ht hb

#print axioms pairRealFrequencyGrowth23
end Q484.JointCrystal
