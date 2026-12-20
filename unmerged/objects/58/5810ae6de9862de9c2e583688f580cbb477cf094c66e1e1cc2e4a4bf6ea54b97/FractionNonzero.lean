import Q484.Signed.ElementaryCharacteristic

namespace Q484.Signed
open PowerSeries

theorem HasElementaryCharacteristic.map_ne_zero {p : ℕ} [Fact p.Prime]
    {M : Type*} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    {h : PowerSeries ℤ_[p]} (lenH : HasElementaryCharacteristic M h)
    {L : Type*} [Field L] {φ : ℤ_[p] →+* L} (hφ : Function.Injective φ) :
    PowerSeries.map φ h ≠ 0 := by
  intro hz
  apply lenH.toLocal.1
  apply PowerSeries.ext
  intro n
  apply hφ
  simpa using congrArg (coeff n) hz

#print axioms HasElementaryCharacteristic.map_ne_zero
end Q484.Signed
