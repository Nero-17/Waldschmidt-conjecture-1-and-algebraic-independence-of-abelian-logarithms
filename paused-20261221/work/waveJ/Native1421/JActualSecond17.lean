import JActual17
namespace Q484.Native1421
theorem incrementFromProduct {ι R Node Emb : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R]
    (τ : R) (M : Node → Emb → Matrix ι ι R)
    (D : Emb → Matrix ι ι R) (K : Node → Matrix ι ι R)
    (hτ : IsUnit τ)
    (h : ∀ a ρ, (D ρ * K a) * M a ρ = τ • (1 : Matrix ι ι R)) :
    ∀ a ρ, τ • (M a ρ)⁻¹ = D ρ * K a := by
  refine incrementAtAllEmbeddings τ M D K ?_ h
  intro a ρ
  have hu : IsUnit ((D ρ * K a).det * (M a ρ).det) := by
    rw [← Matrix.det_mul, h a ρ, Matrix.det_smul, Matrix.det_one, mul_one]
    exact hτ.pow _
  exact isUnit_of_mul_isUnit_right hu
end Q484.Native1421
