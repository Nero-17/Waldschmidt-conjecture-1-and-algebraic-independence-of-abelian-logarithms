import Q484.SignedDirection.DirectionCommonLead
namespace Q484.Signed
open PowerSeries
open scoped Classical
attribute [local instance] lambdaNormalization

theorem directionCharacteristicNormalize {p : ℕ} [Fact p.Prime]
    {L : Type} [Field L] (φ : ℤ_[p] →+* L)
    {M N : Type} [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M]
    [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    (κ : M) {h h₀ g g₀ : PowerSeries ℤ_[p]}
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenH₀ : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h₀)
    (lenG : HasElementaryCharacteristic N g)
    (lenG₀ : HasElementaryCharacteristic N g₀)
    (V R : Fin 2 → PowerSeries L)
    (arithmetic : ∀ i, V i * PowerSeries.map φ h₀ = R i * PowerSeries.map φ g₀) 
    (r : ℕ) (low : ∀ k < r, signedRowCoeff k V = 0) :
    ∃ A : Fin 2 → PowerSeries L,
      (∀ i, A i * PowerSeries.map φ h = R i * PowerSeries.map φ g) ∧
      (∀ k < r, signedRowCoeff k A = 0) ∧
      ∀ B : Fin 2 → L, (∃ w : ℤ_[p]ˣ, signedRowCoeff r V = φ (w : ℤ_[p]) • B) →
        ∃ w : ℤ_[p]ˣ, signedRowCoeff r A = φ (w : ℤ_[p]) • B := by
  obtain ⟨u,hu⟩ := directionCommonUnit φ κ lenH lenH₀ lenG lenG₀ V R arithmetic
  obtain ⟨hz,w,hw⟩ := directionCommonLead φ V u r low
  refine ⟨fun i => V i * PowerSeries.map φ (u : PowerSeries ℤ_[p]), hu, hz, ?_⟩
  rintro B ⟨v,hv⟩
  exact ⟨w * v, hw.trans (by rw [hv, Units.val_mul, map_mul, mul_smul])⟩

#print axioms directionCharacteristicNormalize
end Q484.Signed
