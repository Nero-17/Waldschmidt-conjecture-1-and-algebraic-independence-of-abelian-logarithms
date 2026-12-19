import Q484.HeightFull.CommonFrame
namespace Q484.Signed.Direct
open Q484.HeightDisk
variable {F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]

theorem chosenTowerLocalRatMap (σ : F →+* K) (D : PowerSeries ℚ) :
    PowerSeries.map σ (PowerSeries.map (algebraMap ℚ F) D) =
      PowerSeries.map (algebraMap ℚ K) D := by
  ext n
  simp only [PowerSeries.coeff_map]
  exact DFunLike.congr_fun (Subsingleton.elim (σ.comp (algebraMap ℚ F)) (algebraMap ℚ K))
    (PowerSeries.coeff n D)

theorem chosenTowerLocalScalar (σ : F →+* K) (D : PowerSeries ℚ) :
    PowerSeries.map σ (PowerSeries.map (algebraMap ℚ F) (scalarSeries D)) =
      scalarSeries (PowerSeries.map (algebraMap ℚ K) D) := by
  rw [chosenTowerLocalRatMap,series_scalar_map]

theorem chosenTowerLocalLong (σ : F →+* K) (W T : PowerSeries ℚ) (b₂ : ℚ) :
    PowerSeries.map σ (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ T b₂))) =
      scalarSeries (longX (PowerSeries.map (algebraMap ℚ K) W)⁻¹
        (PowerSeries.map (algebraMap ℚ K) T) (algebraMap ℚ K b₂)) := by
  rw [chosenTowerLocalScalar,longX_map,series_inverse_map]
#print axioms chosenTowerLocalLong
end Q484.Signed.Direct
