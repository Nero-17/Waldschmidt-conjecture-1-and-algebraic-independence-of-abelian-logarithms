import Q484.Signed.CharacteristicUnique
import Q484.SignedOrders.FractionNonzero

namespace Q484.Signed
open PowerSeries
open scoped Classical
attribute [local instance] lambdaNormalization

theorem directionCommonUnit {p : ℕ} [Fact p.Prime]
    {L : Type} [Field L] (φ : ℤ_[p] →+* L)
    {M N : Type} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (κ : M) {h h₀ g g₀ : PowerSeries ℤ_[p]}
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenH₀ : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h₀)
    (lenG : HasElementaryCharacteristic N g)
    (lenG₀ : HasElementaryCharacteristic N g₀)
    (V R : Fin 2 → PowerSeries L)
    (arithmetic : ∀ i, V i * PowerSeries.map φ h₀ = R i * PowerSeries.map φ g₀) :
    ∃ u : (PowerSeries ℤ_[p])ˣ, ∀ i,
      (V i * PowerSeries.map φ (u : PowerSeries ℤ_[p])) * PowerSeries.map φ h =
        R i * PowerSeries.map φ g := by
  obtain ⟨a,ha⟩ := lenH.toLocal.associated lenH₀.toLocal
  obtain ⟨b,hb⟩ := lenG₀.toLocal.associated lenG.toLocal
  refine ⟨a * b, fun i => ?_⟩
  rw [Units.val_mul, map_mul, ← hb, map_mul]
  have eq := arithmetic i
  rw [← ha, map_mul] at eq
  calc
    _ = (V i * (PowerSeries.map φ h * PowerSeries.map φ (a : PowerSeries ℤ_[p]))) *
        PowerSeries.map φ (b : PowerSeries ℤ_[p]) := by ring
    _ = _ := by rw [eq]; ring

#print axioms directionCommonUnit
end Q484.Signed
