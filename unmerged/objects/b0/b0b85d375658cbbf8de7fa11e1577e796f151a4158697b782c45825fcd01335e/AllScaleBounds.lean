import Q484.Unnumbered.AllScaleFinal
namespace Q484.Tensor
open Real

theorem sepFullBounds {m : ℕ} {z : ℤ} (D C : ℕ) (q : ℚ) (d : ℕ)
    (hm : 2 ≤ (m : ℝ)) (hd : (d : ℝ)+1 ≤ m) (hf : (Nat.factorial 9 : ℝ) ≤ m)
    (hz : (|z| : ℝ) ≤ (m : ℝ)^D)
    (h1 : 2*(m : ℝ)^(D+2+(D+2)+2) < q.den)
    (h2 : (m : ℝ)^(C+3) / 2^m < 1 / (2*(q.den : ℝ))) :
    ((d : ℝ)+1) * ((Nat.factorial 9 : ℝ)*m) * ((m : ℝ)^C/2^m) < 1/(2*(q.den : ℝ)) ∧
    2 * (|((1-z)*(((2 : ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1)+1+z) : ℤ)| : ℝ) *
      ((Nat.factorial 9 : ℝ)*m) < q.den := by
  have h0 : 1 ≤ (m : ℝ) := by linarith
  have hp : 0 < (m : ℝ) := by linarith
  have hb : ((2 : ℝ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊) ≤ m := by
    have hl : 0 < log 2 := Real.log_pos (by norm_num)
    have ht := Real.log_nonneg h0
    apply (Real.log_le_log_iff (by positivity) hp).mp
    rw [Real.log_pow]
    apply (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hl.le).trans
    rw [mul_assoc,div_mul_cancel₀ _ hl.ne']
    linarith
  have hu : |(z : ℝ)| ≤ (m : ℝ)^D := by exact_mod_cast hz
  have hv : (m : ℝ) + (m : ℝ)^D ≤ (m : ℝ)^(D+2) := by
    have ha := pow_le_pow_right₀ h0 (show 1 ≤ D+1 by omega)
    rw [pow_one] at ha
    have he := pow_le_pow_right₀ h0 (show D ≤ D+1 by omega)
    rw [pow_succ _ (D+1)]
    linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (m : ℝ)^(D+1) by positivity)]
  constructor
  · apply lt_of_le_of_lt _ h2
    calc
      _ ≤ (m : ℝ)*(m*m : ℝ)*((m : ℝ)^C/2^m) := by gcongr
      _ = _ := by rw [pow_add]; ring
  · apply lt_of_le_of_lt _ h1
    rw [sub_add_cancel,Int.cast_mul,abs_mul]
    push_cast
    have ha : |1 - (z : ℝ)| ≤ (m : ℝ)^(D+2) := by
      apply (abs_sub _ _).trans
      rw [abs_one]
      linarith
    have he : |(2 : ℝ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ + (z : ℝ)| ≤ (m : ℝ)^(D+2) := by
      apply (abs_add_le _ _).trans
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^⌊(19/20 : ℝ) * (log m / log 2)⌋₊)]
      linarith
    rw [pow_add _ (D+2+(D+2)) 2,pow_add _ (D+2) (D+2),sq,← mul_assoc (2 : ℝ) ((m : ℝ)^(D+2) * (m : ℝ)^(D+2))]
    gcongr

#print axioms sepFullBounds
end Q484.Tensor

