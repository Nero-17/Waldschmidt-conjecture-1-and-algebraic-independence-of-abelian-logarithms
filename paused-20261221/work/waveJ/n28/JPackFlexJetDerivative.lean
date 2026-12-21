import JPackFlexWeightedForm
import JPackFlexJetDirections
namespace Q484.N28
open Q484.CrystalFull PowerSeries
variable {K : Type} [NormedField K] [CharZero K]

theorem flexJetChain (a w : Fin 5 → K) (n : ℕ) (p : MvPolynomial (Fin 5) K) :
    let h := (2 : K)^n
    let E := MvPolynomial.aeval (jetShiftLine a (h • w))
    derivative (E p) =
      C h * (∑ i : Fin 5, C (w i) * E (MvPolynomial.pderiv i p)) := by
  intro h E
  unfold E
  rw [jetShiftLine_derivative,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc]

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
  have hc (m : ℕ) (p : MvPolynomial (Fin 5) K) :
      derivative (U^m*E p) = C h*U^m*d p := by
    have hz : derivative (U^m) = 0 := by
      unfold U
      rw [← map_pow,derivative_C]
    have hp : derivative (E p) = C h*d p := flexJetChain a w n p
    rw [Derivation.leibniz,hz,hp]
    simp only [smul_eq_mul]
    ring
  rw [hc,hc,hc]
  exact flex_weighted_form U (C h) (E c) (E A) (E B) h₂ h₄ h₆ (d c) (d A) (d B)

end Q484.N28
