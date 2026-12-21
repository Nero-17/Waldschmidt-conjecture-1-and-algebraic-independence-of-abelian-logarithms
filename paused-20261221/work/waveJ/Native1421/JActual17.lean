import Mathlib
namespace Q484.Native1421
theorem incrementAtAllEmbeddings {ι R Node Emb : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R]
    (τ : R) (M : Node → Emb → Matrix ι ι R)
    (D : Emb → Matrix ι ι R) (K : Node → Matrix ι ι R)
    (hM : ∀ a ρ, IsUnit (M a ρ).det)
    (h : ∀ a ρ, (D ρ * K a) * M a ρ = τ • (1 : Matrix ι ι R)) :
    ∀ a ρ, τ • (M a ρ)⁻¹ = D ρ * K a := by
  intro a ρ
  calc
    τ • (M a ρ)⁻¹ = (τ • (1 : Matrix ι ι R)) * (M a ρ)⁻¹ := by
      rw [smul_mul_assoc, one_mul]
    _ = ((D ρ * K a) * M a ρ) * (M a ρ)⁻¹ := by rw [h a ρ]
    _ = D ρ * K a := by rw [mul_assoc, Matrix.mul_nonsing_inv _ (hM a ρ), mul_one]
end Q484.Native1421
