import Q484.CrystalFull.JetTransportIntegral
namespace Q484.CrystalFull
open PowerSeries
variable {σ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]

theorem jetPolynomial_sum (u : K) (P : Polynomial K) :
    HasSum (fun n : ℕ => coeff n (Polynomial.aeval (X : PowerSeries K) P) * u^n)
      (P.eval u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,Polynomial.eval_add,add_mul]
    exact hp.add hq
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,
      map_pow,Polynomial.aeval_X,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    change HasSum (fun j : ℕ => coeff j (C a * (X : PowerSeries K)^n) * u^j) _
    convert hasSum_single n (f := fun j : ℕ => coeff j (C a * (X : PowerSeries K)^n) * u^j)
      (by intro j hj; simp [coeff_C_mul,coeff_X_pow,hj,Ne.symm hj]) using 1
    simp [coeff_C_mul,coeff_X_pow]

theorem jetStandard_c_at [IsUltrametricDist K] [CompleteSpace K] (φ : F →+* K)
    (A B : Polynomial F) (h : (A^3-27*B^2).eval 0 ≠ 0)
    (u : F) (c : jetConvergent (φ u)) (hc : c.val = (jetStandardBase (σ:=σ) φ A B h).c) :
    constantCoeff c.val = φ (A.eval 0)/2 ∧ jetAt (φ u) c = φ (A.eval u)/2 := by
  change c.val = Polynomial.aeval (X : PowerSeries K) (A.map φ) * C (2:K)⁻¹ at hc
  constructor
  · rw [hc,map_mul,constantCoeff_C,jetSeries_aeval_zero,div_eq_mul_inv]
    congr 1
    simpa using Polynomial.eval_map_apply φ A (0:F)
  · have ee : (A.map φ).eval (φ u) = φ (A.eval u) := by
      simpa using (Polynomial.eval_map_apply φ A u)
    rw [jetAt_apply,hc,div_eq_mul_inv,← ee,
      ← (jetPolynomial_sum (φ u) (A.map φ)).tsum_eq,← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [coeff_mul_C,mul_right_comm]

end Q484.CrystalFull
