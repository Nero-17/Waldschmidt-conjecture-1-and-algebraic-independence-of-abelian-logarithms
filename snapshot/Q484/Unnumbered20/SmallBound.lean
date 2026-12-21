import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Q484.Unnumbered20

theorem small_bound {B e d : ℕ} {D : ℝ} (hB : 1 ≤ B) (he : e ≤ 9)
    (hD : 1 < D) (hd : D ≤ (d : ℝ))
    (hlog : 9 * Real.log (B : ℝ) ≤ Real.log D) :
    1 < d ∧ B ^ e ≤ d := by
  have hb : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hp : 0 < (B : ℝ) := zero_lt_one.trans_le hb
  have hpow : (B : ℝ) ^ 9 ≤ D := by
    apply (Real.log_le_log_iff (pow_pos hp 9) (zero_lt_one.trans hD)).mp
    rw [Real.log_pow]
    exact_mod_cast hlog
  constructor
  · exact_mod_cast hD.trans_le hd
  · have h := (pow_le_pow_right₀ hb he).trans (hpow.trans hd)
    exact_mod_cast h

#print axioms small_bound

theorem small_error (m : ℕ) : 1 / (2 : ℝ) ^ (m ^ 4) ≤ 1 / (2 : ℝ) ^ m := by
  have hm : m ≤ m ^ 4 := by
    cases m with
    | zero => decide
    | succ n =>
      simpa only [pow_one] using
        (pow_le_pow_right₀ (Nat.succ_pos n) (show 1 ≤ (4 : ℕ) by decide))
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm)

#print axioms small_error

end Q484.Unnumbered20
