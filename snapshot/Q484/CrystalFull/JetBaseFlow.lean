import Mathlib

namespace Q484.CrystalFull
open MvPowerSeries

theorem jet_base_flow {σ F : Type*} [Field F] [CharZero F]
    (u W : MvPowerSeries (Option σ) F) (Δ : Polynomial F)
    (hu : pderiv none u = 1) (hW : Polynomial.aeval u Δ * W = 1) :
    pderiv none W = -Polynomial.aeval u Δ.derivative * W^2 := by
  have h := congrArg (pderiv (none : Option σ)) hW
  rw [Derivation.leibniz, Derivation.map_aeval, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hu, mul_one, Derivation.map_one_eq_zero] at h
  linear_combination W * h - (pderiv none W) * hW

end Q484.CrystalFull
