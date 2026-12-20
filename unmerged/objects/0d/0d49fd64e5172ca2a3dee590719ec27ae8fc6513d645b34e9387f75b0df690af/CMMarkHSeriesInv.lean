import Q484.Signed.CMMarkMixedDeriv

namespace Q484.Signed
open PowerSeries

variable {F : Type} [Field F] [CharZero F]

theorem cmMarkHKernel_bSeries_neg (b : ℕ → F) :
    cmMarkHKernel (bSeries (-b)) = -cmMarkHKernel (bSeries b) := by
  have hb (i : ℕ) : bSeries (-b) i = -bSeries b i := by
    ext j
    simp [bSeries, neg_div]
  ext n
  cases n <;> simp [cmMarkHKernel, hb, neg_mul]

theorem cmMarkHSeries_mul_neg (b : ℕ → F) :
    cmMarkHSeries (bSeries b) * cmMarkHSeries (bSeries (-b)) = 1 := by
  have hd : derivative (cmMarkHSeries (bSeries b) * cmMarkHSeries (bSeries (-b))) = 0 := by
    rw [Derivation.leibniz, cmMarkHSeries_derivative, cmMarkHSeries_derivative,
      cmMarkHKernel_bSeries_neg, map_neg, smul_eq_mul, smul_eq_mul]
    ring
  have hc (a : ℕ → F) : constantCoeff (cmMarkHSeries (bSeries a)) = 1 := by
    simpa [cmMarkHDeriv] using cmMarkHDeriv_zero (bSeries a)
  ext n : 1
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff, map_mul, hc, hc, one_mul, map_one]
  | succ n =>
    have he := congrArg (coeff n) hd
    rw [coeff_derivative, map_zero] at he
    have hn : (n : PowerSeries F) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp he).resolve_right hn

end Q484.Signed
