import Q484.HeightFull.N6Plane
import Q484.Spectral.InjectivePlacementN6

namespace Q484.HeightFull
open Q484.Spectral
open scoped Classical

noncomputable def N6Plane.pullback {T : ImageTarget} (data : PositivePlacementData T)
    (f : ℝ × ℝ → T.Y) (hf : ∀ x y, T.dist (f x) (f y) = cartesianLength x y) :
    N6Plane where
  cost S _ x := T.cost S (f ∘ x)
  collapse S _ y D _ V h := data.collapse S (f y) D V h
  transport S _ x y D _ V h := by
    simpa only [Function.comp_apply, hf] using data.transport S (f ∘ x) (f ∘ y) D V h
  positive S _ _ x h := by
    obtain ⟨i,j,hij⟩ := h
    exact data.positive S (f ∘ x) ⟨i,j,by simpa only [Function.comp_apply, hf] using hij⟩
  group S _ _ x I _ e D _ V h := data.group S (f ∘ x) I e D V h
  wire x i j h := (data.wire (f ∘ x) i j h).trans (hf _ _)

theorem n6PlanePullback (complete : Set ImageTarget)
    (data : ∀ T ∈ complete, InjectivePlacementN6 T)
    (plane : ∃ T ∈ complete, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y) : Nonempty N6Plane := by
  obtain ⟨T, ht, f, hf⟩ := plane
  exact ⟨N6Plane.pullback (data T ht).full f hf⟩

#print axioms n6PlanePullback
end Q484.HeightFull
