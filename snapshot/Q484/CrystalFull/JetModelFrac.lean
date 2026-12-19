import Q484.CrystalFull.JetPowerFraction

namespace Q484.CrystalFull
noncomputable section
variable (K : Type*) [Field K]

def jetModelFracι : PowerSeries K →ₐ[K] FractionRing (PowerSeries K) :=
  IsScalarTower.toAlgHom K (PowerSeries K) (FractionRing (PowerSeries K))

theorem jetModelFrac_inj : Function.Injective (jetModelFracι K) :=
  IsFractionRing.injective (PowerSeries K) (FractionRing (PowerSeries K))

theorem jetModelFrac_diff (g : PowerSeries K) :
    jetPowerFraction K (jetModelFracι K g) = jetModelFracι K (PowerSeries.derivative g) :=
  jetPowerFraction_apply K g

theorem jetModelFrac_charZero [CharZero K] : CharZero (FractionRing (PowerSeries K)) := by
  constructor
  intro m n h
  apply Nat.cast_injective (R := K)
  apply (algebraMap K (FractionRing (PowerSeries K))).injective
  simpa only [map_natCast] using h

end
end Q484.CrystalFull
