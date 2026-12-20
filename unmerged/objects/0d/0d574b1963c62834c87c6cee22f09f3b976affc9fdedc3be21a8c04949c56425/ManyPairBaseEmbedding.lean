import Mathlib

namespace Q484.JointCrystal

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra Ω ℂ]

theorem manyPairRestrictEmbedding (M : IntermediateField K Ω) [NumberField M] (x : K) :
    ((algebraMap Ω ℂ).comp M.val.toRingHom).toRatAlgHom (algebraMap K M x) =
      algebraMap Ω ℂ (algebraMap K Ω x) := by
  exact congrArg (algebraMap Ω ℂ) (M.val.commutes x)

theorem manyPairBaseEmbedding {I : Type} (g₂ : I → K) (target : I → ℂ)
    (h₂ : ∀ i, algebraMap Ω ℂ (algebraMap K Ω (g₂ i)) = target i) :
    ∃ ii : K, ∀ (M : IntermediateField K Ω) [NumberField M],
      let τ := ((algebraMap Ω ℂ).comp M.val.toRingHom).toRatAlgHom
      ∀ j : K, τ (algebraMap K M j) = Complex.I →
        j = ii ∧ τ (algebraMap K M ii) = Complex.I ∧
          ∀ i, τ (algebraMap K M (g₂ i)) = target i := by
  classical
  let σ := (algebraMap Ω ℂ).comp (algebraMap K Ω)
  let ii := if h : ∃ x, σ x = Complex.I then h.choose else 0
  refine ⟨ii, ?_⟩
  intro M inst τ j hj
  have hj' : σ j = Complex.I := (manyPairRestrictEmbedding M j).symm.trans hj
  have hex : ∃ x, σ x = Complex.I := ⟨j,hj'⟩
  have hi : σ ii = Complex.I := by
    rw [show ii = hex.choose from dif_pos hex]
    exact hex.choose_spec
  exact ⟨σ.injective (hj'.trans hi.symm), (manyPairRestrictEmbedding M ii).trans hi,
    fun i => (manyPairRestrictEmbedding M (g₂ i)).trans (h₂ i)⟩

#print axioms manyPairRestrictEmbedding
#print axioms manyPairBaseEmbedding
end Q484.JointCrystal
