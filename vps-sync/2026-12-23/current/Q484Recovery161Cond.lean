import Q484.CrystalFull.JetShiftPolyDeriv
import JPackFlexWeightedForm

namespace Q484.N28
open Q484.CrystalFull PowerSeries
variable {K : Type} [NormedField K]

-- N28, 3287–3290. The direction in d stays unscaled at the same evaluation E.
theorem recovery161Scale (a w : Fin 5 → K) (n : ℕ) (u : K)
    (p : MvPolynomial (Fin 5) K) (k : ℕ) :
    let h := (2 : K)^n
    let E := MvPolynomial.aeval (jetShiftLine a (h • w))
    derivative ((C u)^k * E p) =
      C h * (C u)^k * (∑ i : Fin 5, C (w i) * E (MvPolynomial.pderiv i p)) := by
  intro h E
  have dh : derivative (E p) =
      C h * (∑ i : Fin 5, C (w i) * E (MvPolynomial.pderiv i p)) := by
    unfold E
    simp only [jetShiftLine_derivative, Pi.smul_apply, smul_eq_mul, map_mul,
      Finset.mul_sum, mul_assoc]
  rw [← map_pow, Derivation.leibniz, derivative_C, dh]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add, map_pow]
  ring

set_option maxHeartbeats 1600000 in
theorem flexJetDerivative (a w : Fin 5 → K) (n : ℕ) (u : K)
    (c A B : MvPolynomial (Fin 5) K) (h₂ h₄ h₆ : PowerSeries K) :
    let h := (2 : K)^n
    let E := MvPolynomial.aeval (jetShiftLine a (h • w))
    let d := fun p : MvPolynomial (Fin 5) K =>
      ∑ i : Fin 5, C (w i) * E (MvPolynomial.pderiv i p)
    let U := C u
    jetShiftForm (U^2*E c) (U^4*E A) (U^6*E B) h₂ h₄ h₆
      (derivative (U^2*E c)) (derivative (U^4*E A)) (derivative (U^6*E B)) *
        !![1,0;0,U^2] =
      (C h*U^12) • ((!![1,0;0,U^2] : Matrix (Fin 2) (Fin 2) (PowerSeries K)) *
        jetShiftForm (E c) (E A) (E B) h₂ h₄ h₆ (d c) (d A) (d B)) := by
  intro h E d U
  have scale (p : MvPolynomial (Fin 5) K) (k : ℕ) :
      derivative (U^k * E p) = C h * U^k * d p := recovery161Scale a w n u p k
  rw [scale c 2, scale A 4, scale B 6]
  exact flex_weighted_form U (C h) (E c) (E A) (E B) h₂ h₄ h₆ (d c) (d A) (d B)

end Q484.N28
