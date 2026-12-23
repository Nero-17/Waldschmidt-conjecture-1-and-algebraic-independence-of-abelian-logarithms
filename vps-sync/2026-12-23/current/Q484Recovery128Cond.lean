import JActualSixth17
namespace Q484.Native1421

/-- Use the product coordinates before solving for either inverse. -/
theorem recovery128_period {ι R S Node Emb Base : Type*}
    [Fintype ι] [DecidableEq ι] [Field R] [CommRing S]
    (τ : R) (res : Emb → Base) (M : Node → Emb → Matrix ι ι R)
    (D Ω : Base → Matrix ι ι R) (K : Node → Matrix ι ι R)
    (hτ : τ ≠ 0) (hM : ∀ a ρ, K a * M a ρ = Ω (res ρ))
    (hD : ∀ b, D b * Ω b = τ • (1 : Matrix ι ι R)) (σ : R →+* S) :
    ∀ a ρ, σ τ • ((M a ρ).map σ)⁻¹ = (D (res ρ)).map σ * (K a).map σ :=
  fifth17PeriodProduct τ res M D Ω K (isUnit_iff_ne_zero.mpr hτ) hM hD σ

theorem recovery128_complex {ι Node Emb Base : Type*}
    [Fintype ι] [DecidableEq ι]
    (res : Emb → Base) (M : Node → Emb → Matrix ι ι ℂ)
    (D Ω : Base → Matrix ι ι ℂ) (K : Node → Matrix ι ι ℂ)
    (hM : ∀ a ρ, K a * M a ρ = Ω (res ρ))
    (hD : ∀ b, D b * Ω b = (2 * (Real.pi : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ)) :
    (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 ∧
    ∀ a ρ, (2 * (Real.pi : ℂ) * Complex.I) • (M a ρ)⁻¹ = D (res ρ) * K a := by
  have hτ : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  refine ⟨hτ, ?_⟩
  intro a ρ
  have h := recovery128_period _ res M D Ω K hτ hM hD (RingHom.id ℂ) a ρ
  simpa using h
end Q484.Native1421
