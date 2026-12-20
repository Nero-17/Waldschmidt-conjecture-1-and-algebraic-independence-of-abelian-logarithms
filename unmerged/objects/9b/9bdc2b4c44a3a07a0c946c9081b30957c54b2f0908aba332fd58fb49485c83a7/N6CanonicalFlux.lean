import Q484.Spectral.N6OfOrdinary
import Q484.Spectral.N6SharedBoundary
import Q484.HeightFull.N6PlanePullback

namespace Q484.Spectral
open Q484.HeightFull

/-- All nonempty complete ordinary targets, before geodesic extension. -/
def n6CompleteTargets : Set ImageTarget :=
  {T | T.ordinary ∧ ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
    ∀ u v, T.dist u v = dist u v}

/-- The CAT(0) part of the same family, with its original distances. -/
def n6CatTargets : Set ImageTarget :=
  {T | T.ordinary ∧ ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
    (∀ u v, T.dist u v = dist u v) ∧
    ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
      dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2}

theorem n6CatSubset : n6CatTargets ⊆ n6CompleteTargets := by
  rintro T ⟨ord,m,c,n,h,_⟩
  exact ⟨ord,m,c,n,h⟩

theorem n6CompleteData (T : ImageTarget) (ht : T ∈ n6CompleteTargets) :
    InjectivePlacementN6 T := n6OfOrdinary ht.1

theorem n6CanonicalFlux
    (extension : n6SpectralExtension n6CompleteTargets n6CatTargets)
    (boundary : n6PricedBoundary n6CompleteTargets) :
    unitTerminalFlux n6CatTargets :=
  n6FluxBoundary (n6SharedBoundary _ _ n6CatSubset n6CompleteData extension boundary).2.2

#print axioms n6CatSubset
#print axioms n6CompleteData
#print axioms n6CanonicalFlux
end Q484.Spectral
