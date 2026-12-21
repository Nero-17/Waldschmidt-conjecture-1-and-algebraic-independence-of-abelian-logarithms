import Q484.CrystalFull.JetIntegralSeries
namespace Q484.CrystalFull
open PowerSeries
variable {R K : Type*} [CommRing R] [NormedField K]

theorem jetSeries_aeval_map (ι : R →+* K) (P : Polynomial R) :
    Polynomial.aeval (X : PowerSeries K) (P.map ι) =
    PowerSeries.map ι (Polynomial.aeval (X : PowerSeries R) P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_pow,Polynomial.map_X,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X,
      PowerSeries.map_X]
    change C (ι a) * (X : PowerSeries K)^n = PowerSeries.map ι (C a) * _
    rw [PowerSeries.map_C]

theorem jetSeries_aeval_zero (P : Polynomial R) :
    constantCoeff (Polynomial.aeval (X : PowerSeries R) P) = P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,Polynomial.eval_add,hp,hq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,
      map_pow,Polynomial.aeval_X,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
      Polynomial.eval_X,PowerSeries.constantCoeff_X]
    change constantCoeff (C a) * _ = _
    rw [constantCoeff_C]

theorem jetDisc_integral (ι : R →+* K) (hι : ∀ a, ‖ι a‖ ≤ 1)
    {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ ≤ 1) (P : Polynomial R)
    (hp : IsUnit (P.eval 0)) (i : Bool) :
    JetSeriesBound ρ 1 (jetDiscSeries (P.map ι) i) := by
  cases i
  · simpa only [PowerSeries.map_X,jetDiscSeries] using jetSeries_integral ι hι hr hr' X
  · rw [jetDiscSeries,jetSeries_aeval_map]
    exact jetSeries_inverse ι hι hr hr' _ (by rw [jetSeries_aeval_zero]; exact hp)

end Q484.CrystalFull
