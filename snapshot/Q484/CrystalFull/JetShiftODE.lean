import Q484.CrystalFull.JetShiftPolynomialMatrix
import Q484.CrystalFull.JetShiftChainMatrix

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]

theorem jetShiftMatrix_ode (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (δ : MvPolynomial σ K) (M : σ → Matrix (Fin 2) (Fin 2) (MvPolynomial σ K))
    (sys : ∀ k, MvPolynomial.aeval (X : σ → MvPowerSeries σ K) δ • P.map (pderiv k) =
      (M k).map (MvPolynomial.aeval (X : σ → MvPowerSeries σ K)) * P)
    (N : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (nz : MvPolynomial.aeval (jetShiftLine a b) δ ≠ 0)
    (pull : (∑ k, PowerSeries.C (b k) • (M k).map (MvPolynomial.aeval (jetShiftLine a b))) =
      MvPolynomial.aeval (jetShiftLine a b) δ • N) :
    (jetShiftMatrix P a b).map PowerSeries.derivative = N * jetShiftMatrix P a b := by
  have hp (i j : Fin 2) (d : σ →₀ ℕ) : ‖coeff d (P i j)‖ ≤ q*((d.degree:ℝ)+1) := by
    have hn := mul_nonneg (by linarith : 0 ≤ q) (Nat.cast_nonneg (α:=ℝ) d.degree)
    exact (hP i j d).trans (max_le (by linarith) (by linarith))
  have e := jetShiftMatrix_cleared P a b hr hr' ha hb hp
    (MvPolynomial.aeval (jetShiftLine a b) δ)
    (fun k => (M k).map (MvPolynomial.aeval (jetShiftLine a b)))
    (fun k => jetShiftMatrix_polynomial_cleared δ (M k) P (P.map (pderiv k)) a b
      hr hr' ha hb hp (fun i j => jetShift_pderiv_bound (P i j) k (hp i j)) (sys k))
  rw [pull,smul_mul_assoc] at e
  ext i j : 1
  exact mul_left_cancel₀ nz (congrArg (fun T : Matrix (Fin 2) (Fin 2) (PowerSeries K) => T i j) e)

end Q484.CrystalFull
