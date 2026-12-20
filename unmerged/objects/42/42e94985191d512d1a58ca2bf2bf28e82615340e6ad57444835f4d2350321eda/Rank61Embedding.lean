import Q484.Criterion.SingleEmbedding
import Q484.Quant.Galois
namespace Q484.HeightFull
open Q484.Criterion Q484.Quant
open scoped Classical
set_option maxHeartbeats 1200000
theorem rank61Embedding
    {L K : Type} [Field L] [Field K] [NumberField L] [NumberField K]
    [Algebra L K] [Algebra L ℂ] [IsScalarTower ℚ L K]
    [FiniteDimensional L K] [IsGalois L K]
    (imag : L) (himag : imag ^ 2 = -1)
    (τ : K →ₐ[ℚ] ℂ) (σ : K →ₐ[ℚ] ℂ)
    (hσ : pairedProlongation (F:=K) L σ) :
    (Function.Injective (orbitEmbedding (F:=L) τ)) ∧
    pairedProlongation (F:=K) L σ ∧
    ∃ ii : K, (∀ φ : K →ₐ[L] ℂ, φ ii = Complex.I) ∧
      conjEmbedding σ ≠ σ := by
  refine ⟨orbitEmbedding_injective (F:=L) τ, hσ, ?_⟩
  obtain ⟨ii,hall⟩ := fixedProlongationChoice (F:=K) imag himag
  refine ⟨ii, (fun φ => (hall φ).1), ?_⟩
  intro h
  obtain ⟨φ,hφ|hφ⟩ := hσ
  · exact (hall φ).2 (hφ ▸ h)
  · exact (hall φ).2 (by rw [hφ, conjEmbedding_twice] at h; exact h.symm)#print axioms rank61Embedding
end Q484.HeightFull




