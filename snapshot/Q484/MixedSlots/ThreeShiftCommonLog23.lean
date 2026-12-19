import Q484.MixedSlots.ThreeShiftCommonDen23

namespace Q484.MixedSlots
open Q484.Smooth
open scoped NumberField

theorem threeShiftCommonLog23 {F : Type} [Field F] [NumberField F]
    (J s b a N D M c : ℕ) (hs : 0 < s) (hb : 0 < b) (ha : 0 < a)
    (hN : 0 < N) (hc : 0 < c) :
    let d := J.factorial * s^J * b * (a * (12*N^4))^(D + J*(2+M))
    let den := Ideal.span {((d*c : ℕ) : 𝓞 F)}
    normalizedLogNorm den ≤
      (J:ℝ) * Real.log ((J:ℝ)+2) + J * Real.log (s:ℝ) + Real.log (b:ℝ) +
      ((D:ℝ)+J*(2+M)) * (Real.log (a:ℝ) + (Real.log 12 + 4 * Real.log (N:ℝ))) +
      Real.log (c:ℝ) := by
  intro d den
  have bound (k : ℕ) (hk : k ≤ J) : k.factorial ≤ (J+2)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) (ih (by omega))
  have hf := Nat.factorial_pos J
  have hfact : Real.log (J.factorial:ℝ) ≤ (J:ℝ) * Real.log ((J:ℝ)+2) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast bound J le_rfl
  unfold den d
  rw [normalizedLogNorm_natCast]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  linarith

#print axioms threeShiftCommonLog23
end Q484.MixedSlots