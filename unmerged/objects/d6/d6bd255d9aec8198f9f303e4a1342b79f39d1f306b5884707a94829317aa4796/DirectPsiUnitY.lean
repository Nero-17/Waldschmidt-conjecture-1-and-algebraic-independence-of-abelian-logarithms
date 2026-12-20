import Q484.HeightDisk.YSeries

namespace Q484.Signed.Direct
open PowerSeries Q484.HeightDisk
variable {K : Type*} [NormedField K] (φ : K →+* ℂ) (F : PowerSeries K)

theorem psiUnitY_constant : constantCoeff (ySeries F) = constantCoeff F := by
  simp [ySeries]

theorem psiUnitY {B : ℝ} (hb : 1 ≤ B)
    (hf : ∀ h, ‖φ (coeff h F)‖ ≤ B^h) (h : ℕ) :
    ‖φ (coeff h (ySeries F))‖ ≤ (2*B)^h := by
  cases h with
  | zero =>
    simpa only [coeff_zero_eq_constantCoeff,psiUnitY_constant,pow_zero] using hf 0
  | succ n =>
    rw [ySeries_succ,map_sub,map_mul,map_mul,map_natCast,map_inv₀,map_ofNat]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_inv,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num]
    have he : ((n+1 : ℕ) : ℝ) + 1 ≤ 2^(n+1) := by
      exact_mod_cast Nat.lt_two_pow_self (n:=n+1)
    rw [mul_pow]
    calc
      _ = (1 + ((n+1:ℕ):ℝ) * 2⁻¹) * ‖φ (coeff (n+1) F)‖ := by ring
      _ ≤ _ := mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) (n+1)])
        (hf _) (norm_nonneg _) (by positivity)

#print axioms psiUnitY
#print axioms psiUnitY_constant
end Q484.Signed.Direct
