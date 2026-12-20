import Mathlib

namespace Q484.HeightComplex

theorem rankRayCoeff {F : Type*} [Field F] (τ : F →+* ℂ)
    (P : PowerSeries (MvPolynomial (Fin 2) F))
    (h : ∀ u : Fin 2 → ℂ, PowerSeries.map (MvPolynomial.eval₂Hom τ u) P = 0) :
    P = 0 := by
  apply PowerSeries.ext
  intro n
  apply MvPolynomial.map_injective τ τ.injective
  apply MvPolynomial.funext
  intro u
  have hn := congrArg (PowerSeries.coeff n) (h u)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_zero] at hn
  rw [PowerSeries.coeff_zero, map_zero, map_zero, MvPolynomial.eval_map]
  exact hn

end Q484.HeightComplex
