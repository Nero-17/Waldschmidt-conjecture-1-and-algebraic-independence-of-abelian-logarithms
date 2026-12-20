import Mathlib
namespace Q484.ReceivingFull

theorem chosen_local_exponent (d : ℕ) (cost limit : ℝ) {R : ℝ} {m : ℕ}
    (hR : 2 ≤ R) (hm : 1 ≤ m) :
    let M := max (min limit ((m:ℝ)*R^cost)) ((m:ℝ)*R^(max (d+3) 41+2) + R^192)
    0 ≤ M ∧ M ≤ (m:ℝ)*R^(max cost (max (↑(max (d+3) 41+2 : ℕ) : ℝ) 192)+1) := by
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 ≤ R := by linarith
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  let e := max cost (max (↑(max (d+3) 41+2 : ℕ) : ℝ) 192)
  have mono (a : ℕ) (ha : (a:ℝ) ≤ e) : R^a ≤ R^e := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le h1 ha
  intro M
  constructor
  · unfold M
    exact (le_max_right _ _).trans' (by positivity)
  change M ≤ (m:ℝ)*R^(e+1)
  rw [Real.rpow_add (by linarith : 0 < R) e 1, Real.rpow_one, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (m:ℝ)*R^e))
  rw [mul_two]
  apply max_le
  · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h1 (show cost ≤ e from le_max_left _ _))
      (Nat.cast_nonneg m)).trans (le_add_of_nonneg_right (by positivity)))
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (mono _ ((le_max_left _ _).trans (le_max_right _ _))) (Nat.cast_nonneg m)
    · exact (mono 192 (by norm_num only [Nat.cast_ofNat]; exact (le_max_right _ _).trans (le_max_right _ _))).trans
        (le_mul_of_one_le_left (by positivity) hm')
#print axioms chosen_local_exponent
end Q484.ReceivingFull
