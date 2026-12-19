import Q484.HeightFull.ChosenPsiDerivClear
import Q484.HeightGrid.HJet
import Q484.Quant.Loss
namespace Q484.Signed.Direct
open Q484.HeightGrid MvPolynomial
variable {F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem psiHKernel_coeff_bound (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) (b : ℕ) (g₂ : F) (hb : 0 < b) (hg : IsIntegral ℤ ((b:F)*(g₂/2)))
    (i : ℕ) (m : Fin 3 →₀ ℕ) :
    ‖σ ((psiHKernel g₂ i).coeff m)‖ ≤ ((p:ℝ)^(b+1))^(i+1) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hb' : ((p:ℝ)⁻¹)^b ≤ ‖(b:K)‖ := by
    refine (hJet_factorial p K b).trans ?_
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.factorial_succ,Nat.cast_mul,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Q484.Quant.integral_norm_le_one (by exact (integralClosure ℤ K).natCast_mem _))
  have h : ‖σ (((b:F)^(i+1)*((i+1).factorial:F))*(psiHKernel g₂ i).coeff m)‖ ≤ 1 :=
    Q484.Quant.integral_norm_le_one (IsIntegral.map σ.toIntAlgHom (psiHKernel_clear b g₂ hg i m))
  simp only [map_mul,map_pow,map_natCast,norm_mul,norm_pow] at h
  have he := (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hb' (i+1)) (hJet_factorial p K (i+1))
      (by positivity) (by positivity)) (norm_nonneg _)).trans h
  rw [← mul_pow,← pow_succ, inv_pow,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one] at he
  exact he
#print axioms psiHKernel_coeff_bound
end Q484.Signed.Direct
