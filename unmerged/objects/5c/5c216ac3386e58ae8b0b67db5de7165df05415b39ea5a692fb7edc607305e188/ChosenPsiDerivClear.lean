import Q484.SignedFull.DirectPsiShift
import Q484.SignedFull.DirectPsiH
import Q484.CrystalFull.JetHeight

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.CrystalFull MvPolynomial
variable {I J F V : Type} [Field F] [CharZero F]

private theorem psi_clear_axis (b : ℕ) (i : V) :
    C (b:F) * X i ∈ jetIntegral V (integralClosure ℤ F).toSubring := by
  exact (jetIntegral _ _).mul_mem (jetIntegral_C _ (jet_nat_mem _ b)) (jetIntegral_X _ i)

private theorem psi_clear_last (b : ℕ) (g₂ : F) (hb : IsIntegral ℤ ((b:F)*(g₂/2))) (i : V) :
    C (b:F) * (6 * (X i * X i) - C (g₂/2)) ∈ jetIntegral V (integralClosure ℤ F).toSubring := by
  let A := (integralClosure ℤ F).toSubring
  let R := jetIntegral V A
  rw [mul_sub, ← map_mul]
  exact R.sub_mem (R.mul_mem (jetIntegral_C A (jet_nat_mem A b))
    (R.mul_mem (by simpa using jet_nat_mem R 6) (R.mul_mem (jetIntegral_X A _) (jetIntegral_X A _))))
    (jetIntegral_C A hb)

theorem directPsiDeriv_clear (b : ℕ) (g₂ : F) (hb : IsIntegral ℤ ((b:F)*(g₂/2)))
    (i : I) (r : Fin 3) (h : ℕ) (m : ChosenGenerator I J →₀ ℕ) :
    IsIntegral ℤ ((b:F)^h * (directPsiDeriv (J:=J) g₂ i r h).coeff m) := by
  classical
  let A := (integralClosure ℤ F).toSubring
  let R := jetIntegral (ChosenGenerator I J) A
  have hd (x : ChosenGenerator I J) : C (b:F) * directPsiDz g₂ i (X x) ∈ R := by
    simp only [directPsiDz,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,pderiv_X,Pi.single_apply]
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc]
    refine R.add_mem (R.add_mem (R.mul_mem (psi_clear_axis _ _) ?_)
      (R.mul_mem (psi_clear_axis _ _) ?_)) (R.mul_mem (psi_clear_last b g₂ hb _) ?_)
    all_goals split <;> simp
  have hp := jetIntegral_iterate A (directPsiDz (J:=J) g₂ i) (b:F) 1 hd
    (X (directPsiAxis i r)) (by simpa using jetIntegral_X (I:=ChosenGenerator I J) A (directPsiAxis i r)) h
  have hm := hp m
  rw [mul_one,coeff_C_mul] at hm
  exact hm

theorem psiHKernel_clear (b : ℕ) (g₂ : F) (hb : IsIntegral ℤ ((b:F)*(g₂/2)))
    (k : ℕ) (m : Fin 3 →₀ ℕ) :
    IsIntegral ℤ (((b:F)^(k+1)*((k+1).factorial:F))*(psiHKernel g₂ k).coeff m) := by
  let A := (integralClosure ℤ F).toSubring
  let R := jetIntegral (Fin 3) A
  have hd (j : Fin 3) : C (b:F) * hjetField (psiHZ g₂) 0 (X j) ∈ R := by
    rw [hjetField_X]
    fin_cases j
    · exact psi_clear_axis b (1 : Fin 3)
    · exact psi_clear_axis b (2 : Fin 3)
    · exact psi_clear_last b g₂ hb (1 : Fin 3)
  cases k with
  | zero =>
    have hm := R.neg_mem (psi_clear_axis b (F:=F) (0 : Fin 3))
    have hm' := hm m
    rw [coeff_neg,coeff_C_mul] at hm'
    rw [psiHKernel,coeff_neg,mul_neg]; norm_num; exact hm'
  | succ k =>
    have hp := jetIntegral_iterate A (hjetField (psiHZ g₂) 0) (b:F) ((b:F)^2) hd
      (X 1) (R.mul_mem (jetIntegral_C A (A.pow_mem (jet_nat_mem A b) _)) (jetIntegral_X A _)) k
    have hm := (R.neg_mem hp) m
    rw [coeff_neg, coeff_C_mul, ← pow_add] at hm
    rw [psiHKernel,coeff_neg,coeff_C_mul,mul_neg,mul_assoc,
      ← mul_assoc (((k+2).factorial:F)), mul_inv_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (k+2)), one_mul]
    exact hm

#print axioms directPsiDeriv_clear
#print axioms psiHKernel_clear
end Q484.Signed.Direct

