import JActualNative17HPDeriv
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

def hpCurve (g₂ g₃ : K) : MvPolynomial (Fin 3) K :=
  X 1 ^ 2 - C (4 : K) * X 0 ^ 3 + C g₂ * X 0 + C g₃

theorem hpZ_curve (g₂ g₃ : K) : hpZ g₂ (hpCurve g₂ g₃) = 0 := by
  have hc (a : K) : hpZ g₂ (C a) = 0 := (hpZ g₂).map_algebraMap a
  have hhalf : 2 * (C (g₂ / 2) : MvPolynomial (Fin 3) K) = C g₂ := by
    have h : (2 : K) * (g₂ / 2) = g₂ := by field_simp
    simpa only [map_mul,map_ofNat] using congrArg (C : K →+* MvPolynomial (Fin 3) K) h
  simp only [hpCurve,pow_succ,pow_zero,one_mul,map_add,map_sub,hpZ_mul,hpZ_X,hpZ_Y,hc]
  rw [map_ofNat]
  linear_combination -(X 1) * hhalf

theorem hpZ_curve_multiple (g₂ g₃ : K) (P : MvPolynomial (Fin 3) K) (n : ℕ) :
    (hpZ g₂ : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K)^[n] (hpCurve g₂ g₃ * P) =
      hpCurve g₂ g₃ * (hpZ g₂ : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K)^[n] P := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hpZ_mul,hpZ_curve,
      mul_zero,add_zero]

#print axioms hpZ_curve_multiple
end
end Q484.Native1421
