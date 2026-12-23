import Q484.Stopping.ComplementProbability

namespace Q484.Stopping
open scoped Classical
open Finset

theorem u10_uniform_moved_complement {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Finite V] [FiniteDimensional K V]
    {W B : Submodule K V} [Fintype (B →ₗ[K] W)]
    (h : IsCompl W B) (γ : V ≃ₗ[K] V) (hm : W.map γ.toLinearMap ≠ W) :
    (∃ (u : W →ₗ[K] W) (v : W →ₗ[K] B)
       (P : (B →ₗ[K] W) → ((W ⧸ LinearMap.ker v) →ₗ[K] (W ⧸ (LinearMap.ker v).map u))),
       v ≠ 0 ∧ (∀ x : W, (u x, v x) = splitCoordinates h (γ.symm x.val)) ∧
       (∀ f x, P f ((LinearMap.ker v).mkQ x) =
         ((LinearMap.ker v).map u).mkQ (graphProjection f (u x, v x))) ∧
       Function.Surjective P ∧
       ∀ b c, Nonempty ({f // P f = b} ≃ {f // P f = c})) ∧
    1 / (Fintype.card K : ℝ) ≤
      ((univ.filter fun f : B →ₗ[K] W => ∃ x : W, x ≠ 0 ∧
        x.val ∈ (pulledGraph h f).map γ.toLinearMap).card : ℝ) /
          Fintype.card (B →ₗ[K] W) := by
  refine ⟨?_, complement_probability h γ hm⟩
  obtain ⟨u,v,_,hv,he,_⟩ := moved_coordinates h γ hm
  obtain ⟨j,a,_,hs,ht⟩ := quotient_coordinates u v
  refine ⟨u,v,restrictedProjection j ((LinearMap.ker v).map u).mkQ a,hv,he,ht,hs,?_⟩
  intro b c
  obtain ⟨g,rfl⟩ := hs b
  obtain ⟨k,rfl⟩ := hs c
  exact ⟨restrictedFiberEquiv j _ a g k⟩

end Q484.Stopping
