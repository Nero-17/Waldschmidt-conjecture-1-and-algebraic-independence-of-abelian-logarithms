import Q484.HeightFull.TwistPrincipalUnit

namespace Q484.Height

theorem twistRadius_lt (p : ℕ) [Fact p.Prime] :
    twistRadius p < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) := by
  by_cases h : p = 2
  · subst p
    norm_num [twistRadius, Real.rpow_neg_one]
  have hp := (Fact.out : p.Prime).two_le
  have h₂ : 2 < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  rw [twistRadius, if_neg h, one_div, ← Real.rpow_neg_one]
  apply Real.rpow_lt_rpow_of_exponent_lt (by linarith)
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < p - 1)]
  linarith

#print axioms twistRadius_lt
end Q484.Height
