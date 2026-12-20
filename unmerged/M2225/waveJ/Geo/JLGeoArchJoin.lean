import JKGeoBallArch
import JKGeoBallConj

open NumberField
open scoped ComplexConjugate

namespace Q484.Refs25

variable {K : Type} [Field K] [NumberField K]

theorem archBall_allEmbeddings (x : K) (c : InfinitePlace K → ℂ)
    (r : InfinitePlace K → ℝ) (center : (K →+* ℂ) → ℂ)
    (compatible : ∀ σ : K →+* ℂ,
      ((∀ y : K, σ y = (InfinitePlace.mk σ).embedding y) ∧
        center σ = archRealCenter c (InfinitePlace.mk σ)) ∨
      ((∀ y : K, σ y = conj ((InfinitePlace.mk σ).embedding y)) ∧
        center σ = conj (archRealCenter c (InfinitePlace.mk σ))))
    (hc : ∀ w, w.IsReal → (c w).im = 0)
    (h : ∀ w : InfinitePlace K, ‖w.embedding x - c w‖ ≤ r w) :
    ∀ σ : K →+* ℂ, ‖σ x - center σ‖ ≤ r (InfinitePlace.mk σ) := by
  have bounds := (ballBounds_bothRepresentatives x (archRealCenter c) r).mp
    ((archRealCenter_ball_iff c hc r x).mpr h)
  intro σ
  rcases compatible σ with ⟨he, hz⟩ | ⟨he, hz⟩
  · rw [he x, hz]
    exact (bounds (InfinitePlace.mk σ)).1
  · rw [he x, hz]
    exact (bounds (InfinitePlace.mk σ)).2

end Q484.Refs25
