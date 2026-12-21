import JActualFifth1721
namespace Q484.Native1421

theorem sixth17PeriodCoordinates {ι R S Node Emb Base : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (τ : R) (res : Emb → Base) (M : Node → Emb → Matrix ι ι R)
    (D Ω : Base → Matrix ι ι R) (K : Node → Matrix ι ι R)
    (hτ : IsUnit τ) (hK : ∀ a, IsUnit (K a).det) (hΩ : ∀ b, IsUnit (Ω b).det)
    (hM : ∀ a ρ, M a ρ = (K a)⁻¹ * Ω (res ρ))
    (hD : ∀ b, D b = τ • (Ω b)⁻¹) (σ : R →+* S) :
    ∀ a ρ, σ τ • ((M a ρ).map σ)⁻¹ = (D (res ρ)).map σ * (K a).map σ := by
  refine fifth17PeriodProduct τ res M D Ω K hτ ?_ ?_ σ
  · intro a ρ
    rw [hM a ρ, ← mul_assoc, Matrix.mul_nonsing_inv _ (hK a), one_mul]
  · intro b
    rw [hD b, smul_mul_assoc, Matrix.nonsing_inv_mul _ (hΩ b)]

end Q484.Native1421
