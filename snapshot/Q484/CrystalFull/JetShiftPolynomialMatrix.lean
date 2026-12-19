import Q484.CrystalFull.JetShiftPolynomial
import Q484.CrystalFull.JetShiftMatrix

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

theorem jetShiftMatrix_polynomial_cleared (δ : MvPolynomial σ K)
    (M : Matrix (Fin 2) (Fin 2) (MvPolynomial σ K))
    (P Q : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {p q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ p*((d.degree:ℝ)+1))
    (hQ : ∀ i j d, ‖coeff d (Q i j)‖ ≤ q*((d.degree:ℝ)+1))
    (h : MvPolynomial.aeval (X : σ → MvPowerSeries σ K) δ • Q =
      M.map (MvPolynomial.aeval (X : σ → MvPowerSeries σ K)) * P) :
    MvPolynomial.aeval (jetShiftLine a b) δ • jetShiftMatrix Q a b =
      M.map (MvPolynomial.aeval (jetShiftLine a b)) * jetShiftMatrix P a b := by
  apply Matrix.ext
  intro i j
  have e := congrArg (fun T : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K) => T i j) h
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.map_apply] at e
  have he := congrArg (fun S => jetShiftSeries S a b) e
  have term (k : Fin 2) := jetShiftSeries_polynomial_hasSum (M i k) (P k j) a b
    (jetShiftSeries_all _ _ _ hr hr' ha hb (hP k j))
  change jetShiftSeries (MvPolynomial.aeval X δ * Q i j) a b =
    jetShiftSeries (MvPolynomial.aeval X (M i 0) * P 0 j +
      MvPolynomial.aeval X (M i 1) * P 1 j) a b at he
  rw [jetShiftSeries_polynomial_mul _ _ _ _ hr hr' ha hb (hQ i j),
    jetShiftSeries_add _ _ a b (term 0).1 (term 1).1,(term 0).2,(term 1).2] at he
  simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.map_apply,jetShiftMatrix] using he

end Q484.CrystalFull
