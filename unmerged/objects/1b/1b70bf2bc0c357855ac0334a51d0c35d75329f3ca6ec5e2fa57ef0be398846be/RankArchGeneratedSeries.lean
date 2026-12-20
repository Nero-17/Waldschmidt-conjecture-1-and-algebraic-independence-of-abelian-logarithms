import Q484.HeightFull.ChosenTowerLocalScalar
namespace Q484.HeightFull
open Q484.HeightDisk Q484.Signed.Direct

theorem rankArchGeneratedSeries {F L : Type} [Field F] [CharZero F] [NormedField L] [CharZero L]
    (σ : F →+* L) (E : WeierstrassCurve ℚ) (W Z : PowerSeries ℚ) :
    PowerSeries.map σ (PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W⁻¹ Z E.b₂))) =
      scalarSeries (longX (PowerSeries.map (algebraMap ℚ L) W)⁻¹
        (PowerSeries.map (algebraMap ℚ L) Z) ((E.map (algebraMap ℚ F)).map σ).b₂) := by
  rw [chosenTowerLocalLong, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₂]
  have hb : σ (algebraMap ℚ F E.b₂) = algebraMap ℚ L E.b₂ :=
    DFunLike.congr_fun (Subsingleton.elim (σ.comp (algebraMap ℚ F)) (algebraMap ℚ L)) E.b₂
  rw [hb]

#print axioms rankArchGeneratedSeries
end Q484.HeightFull
