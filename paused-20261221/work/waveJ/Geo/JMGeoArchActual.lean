import JLGeoArchJoin
open NumberField
open scoped ComplexConjugate
namespace Q484.Refs25
variable {K : Type} [Field K] [NumberField K]
theorem archBall_allEmbeddings_of_conjugate (x : K) (c : InfinitePlace K → ℂ)
    (r : InfinitePlace K → ℝ) (center : (K →+* ℂ) → ℂ)
    (chosen : ∀ w : InfinitePlace K, center w.embedding = c w)
    (conjugate : ∀ σ : K →+* ℂ, center (ComplexEmbedding.conjugate σ) = conj (center σ))
    (hc : ∀ w, w.IsReal → (c w).im = 0)
    (h : ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) :
    ∀ σ : K →+* ℂ, ‖σ x - center σ‖ ≤ r (InfinitePlace.mk σ) := by
  refine archBall_allEmbeddings x c r center ?_ hc h
  intro σ
  rw [archRealCenter_eq c hc]
  have he : InfinitePlace.mk σ = InfinitePlace.mk (InfinitePlace.mk σ).embedding :=
    (InfinitePlace.mk_embedding (InfinitePlace.mk σ)).symm
  rcases InfinitePlace.mk_eq_iff.mp he with hs | hs
  · left
    exact ⟨fun y => DFunLike.congr_fun hs y, (congrArg center hs).trans (chosen _)⟩
  · right
    have eq : σ = ComplexEmbedding.conjugate (InfinitePlace.mk σ).embedding := by
      first | exact hs | simpa using congrArg ComplexEmbedding.conjugate hs
    refine ⟨fun y => DFunLike.congr_fun eq y, ?_⟩
    exact (congrArg center eq).trans ((conjugate _).trans (congrArg (fun z : ℂ => conj z) (chosen _)))
end Q484.Refs25
