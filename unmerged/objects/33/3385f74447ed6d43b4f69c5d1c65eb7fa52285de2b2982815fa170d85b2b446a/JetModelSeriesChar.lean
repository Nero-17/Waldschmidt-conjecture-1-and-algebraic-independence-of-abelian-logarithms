import Q484.CrystalFull.JetModelCenterOfPeriods
import Q484.CrystalFull.JetModelSharedCurves

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPowerSeries Matrix
variable {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem jetModelSeriesChar (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ)) :
    CharP (ResidueField (PowerSeries (traceTransportBall K))) ℓ := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : ℓ.Prime)).mpr
  rw [← map_natCast (residue (PowerSeries (traceTransportBall K))),residue_eq_zero_iff]
  change ¬ IsUnit (ℓ : PowerSeries (traceTransportBall K))
  intro e
  apply jetModelBallNonunit hπ
  simpa only [map_natCast] using e.map PowerSeries.constantCoeff

theorem jetModelCenterCurve (φ : F →+* K) (E₀ : WeierstrassCurve F) (E : WeierstrassCurve F) (u : F) :
    (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u)).map
      ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ)) = E₀.map φ := by
  have e (W : WeierstrassCurve (Polynomial F)) :
      W.map ((Polynomial.evalRingHom (φ 0)).comp (Polynomial.mapRingHom φ)) =
        (W.map (Polynomial.evalRingHom 0)).map φ := by
    ext1 <;> exact Polynomial.eval_map_apply φ 0
  have a := e (jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E u))
  rw [map_zero,jetModelInterpolate_center] at a
  exact a
end Q484.CrystalFull
