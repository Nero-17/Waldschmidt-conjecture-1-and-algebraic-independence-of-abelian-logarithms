import Q484.SignedFull.DirectPsiScalarUnit
import Q484.HeightFull.ChosenTotalSums
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
open scoped Classical
variable {I J F : Type} [Field F] {d : ℕ} {K : Type} [NormedField K]
set_option backward.isDefEq.respectTransparency true

theorem chosenTotalScalar
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) K)
    (σ : F →+* K) (j : I) (u : PowerSeries F) (q v : K)
    (hq : φ (X (.inl (.inl (j,0)))) = MvPowerSeries.C q)
    (hφ : ∀ a : F, φ (C (C a)) = MvPowerSeries.C (σ a))
    (hu : HasSum (fun n => PowerSeries.coeff n (PowerSeries.map σ u) * q^n) v) :
    chosenTotalSums (PowerSeries.map φ (psiScalarUnit J j u)) (MvPowerSeries.C v) := by
  intro k
  simp only [PowerSeries.coeff_map,psiScalarUnit_coeff,map_mul,map_pow,hq,hφ]
  simp only [
    ← map_pow MvPowerSeries.C,← map_mul MvPowerSeries.C,MvPowerSeries.coeff_C]
  by_cases hk : k = 0
  · subst k
    simpa [PowerSeries.coeff_map,mul_comm] using hu
  · simp [hk,Ne.symm hk]
#print axioms chosenTotalScalar
end Q484.Signed.Direct
