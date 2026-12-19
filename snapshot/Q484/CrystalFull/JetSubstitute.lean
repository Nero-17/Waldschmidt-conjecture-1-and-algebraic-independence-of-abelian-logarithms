import Mathlib

namespace Q484.CrystalFull
open MvPowerSeries.WithPiTopology
noncomputable section

variable {σ S : Type*} [CommRing S] (z : MvPowerSeries σ S)
    (hz : MvPowerSeries.constantCoeff z = 0)

def jetSubstitute (h : MvPowerSeries.constantCoeff z = 0) :
    PowerSeries (MvPowerSeries σ S) →+* MvPowerSeries σ S :=
  letI : UniformSpace S := ⊥
  PowerSeries.eval₂Hom (φ := RingHom.id (MvPowerSeries σ S)) (a := z)
    continuous_id (isTopologicallyNilpotent_of_constantCoeff_zero h)

theorem jetSubstitute_eq_eval₂ :
  letI : UniformSpace S := ⊥
  ⇑(jetSubstitute z hz) = PowerSeries.eval₂ (RingHom.id (MvPowerSeries σ S)) z := by
  let _ : UniformSpace S := ⊥
  exact PowerSeries.coe_eval₂Hom (φ := RingHom.id (MvPowerSeries σ S)) (a := z)
    continuous_id (isTopologicallyNilpotent_of_constantCoeff_zero hz)

@[simp] theorem jetSubstitute_X : jetSubstitute z hz PowerSeries.X = z := by
  let _ : UniformSpace S := ⊥
  rw [jetSubstitute_eq_eval₂, PowerSeries.eval₂_X]

@[simp] theorem jetSubstitute_C (a : MvPowerSeries σ S) :
    jetSubstitute z hz (PowerSeries.C a) = a := by
  let _ : UniformSpace S := ⊥
  rw [jetSubstitute_eq_eval₂, PowerSeries.eval₂_C]
  rfl

theorem jetSubstitute_hasSum (f : PowerSeries (MvPowerSeries σ S)) :
    letI : UniformSpace S := ⊥
    HasSum (fun n => PowerSeries.coeff n f * z ^ n) (jetSubstitute z hz f) := by
  let _ : UniformSpace S := ⊥
  rw [jetSubstitute_eq_eval₂]
  exact PowerSeries.hasSum_eval₂ (φ := RingHom.id (MvPowerSeries σ S)) (a := z)
    continuous_id (isTopologicallyNilpotent_of_constantCoeff_zero hz) f

end
end Q484.CrystalFull
