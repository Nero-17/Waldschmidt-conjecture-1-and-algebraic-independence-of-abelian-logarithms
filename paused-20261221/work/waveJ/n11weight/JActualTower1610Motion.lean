import JActualTower1610Chart
namespace Q484.Curve.Tower1610
open Module

theorem tangentBound {ι K : Type*} [Fintype ι] [Field K]
    (r a : ι → ℕ) (S : ∀ i, Submodule K (Fin (r i) → K))
    (motion : ∀ i, S i →ₗ[K] (Fin (a i - r i) → K))
    (dom : ∀ f : ∀ i, (Fin (r i) → K) →ₗ[K] (Fin (a i - r i) → K),
      ∃ t : K, ∀ i, restrictRows (S i) (f i) = t • motion i) :
    (∑ i, finrank K (S i) * (a i - r i)) ≤ 1 := by
  classical
  let speed : K →ₗ[K] (∀ i, S i →ₗ[K] (Fin (a i - r i) → K)) :=
    (LinearMap.id : K →ₗ[K] K).smulRight motion
  have hs : Function.Surjective speed := by
    intro g
    have split (i : ι) : ∃ q : (Fin (r i) → K) →ₗ[K] S i,
        q.comp (S i).subtype = LinearMap.id :=
      LinearMap.exists_leftInverse_of_injective (S i).subtype
        (LinearMap.ker_eq_bot.mpr (S i).subtype_injective)
    choose q hq using split
    obtain ⟨t, ht⟩ := dom (fun i => (g i).comp (q i))
    refine ⟨t, ?_⟩
    funext i
    change t • motion i = g i
    rw [← ht i]
    change (g i).comp ((q i).comp (S i).subtype) = g i
    rw [hq i]
    rfl
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype, Module.finrank_self] at h
  simpa only [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin] using h

#print axioms tangentBound
end Q484.Curve.Tower1610
