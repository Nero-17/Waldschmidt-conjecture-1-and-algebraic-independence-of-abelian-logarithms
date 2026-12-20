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
  obtain ⟨ii,hii,hne⟩ := fixedProlongationChoice (F:=K) imag himag
  exact ⟨ii,hii,? _⟩
  intro h
  exact hne (by
    obtain ⟨φ,hφ|hφ⟩ := hσ
    · rw [hφ] at h
      exact h
    · rw [hφ] at h
      exact (conjEmbedding_twice σ).trans h)
#print axioms rank61Embedding
end Q484.HeightFull

