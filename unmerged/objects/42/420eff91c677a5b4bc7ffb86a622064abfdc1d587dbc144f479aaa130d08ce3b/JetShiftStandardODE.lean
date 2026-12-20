import Q484.CrystalFull.JetShiftClear
import Q484.CrystalFull.JetShiftODE

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ τ K F : Type*} [NormedField K] [CharZero K] [Field F] [CharZero F]
    [Fintype τ] [IsUltrametricDist K] [CompleteSpace K]

theorem jetShiftStandard_ode (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K))
    (a b : τ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (c U V : MvPolynomial τ K)
    (sys : ∀ k, MvPolynomial.aeval (X : τ → MvPowerSeries τ K) (U^3-27*V^2) • P.map (pderiv k) =
      (jetShiftNumerator c U V k).map (MvPolynomial.aeval (X : τ → MvPowerSeries τ K)) * P)
    (hU : MvPolynomial.aeval (jetShiftLine a b) U =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ))
    (hV : MvPolynomial.aeval (jetShiftLine a b) V =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ)) :
    let s := jetStandardBase (σ:=σ) φ A B h
    (jetShiftMatrix P a b).map PowerSeries.derivative =
      jetShiftLongConnection (MvPolynomial.aeval (jetShiftLine a b) c) s.α s.β s.k *
        jetShiftMatrix P a b := by
  intro s
  obtain ⟨nz,e⟩ := jetShift_standard_clear (σ:=σ) φ A B h (MvPolynomial.aeval (jetShiftLine a b) c)
  refine jetShiftMatrix_ode P a b hq hr hr' ha hb hP _ _ sys _ ?_ ?_
  · rw [map_sub,map_pow,map_mul,map_ofNat,map_pow,hU,hV]
    exact nz
  · rw [jetShiftNumerator_line]
    dsimp only
    rw [map_sub,map_pow,map_mul,map_ofNat,map_pow,hU,hV]
    exact e

end Q484.CrystalFull
