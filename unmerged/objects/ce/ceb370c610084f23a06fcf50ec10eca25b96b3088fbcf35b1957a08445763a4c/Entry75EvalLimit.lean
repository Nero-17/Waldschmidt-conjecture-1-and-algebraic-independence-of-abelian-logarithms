import Mathlib

namespace Q484.JointCrystal
open Filter Topology
variable {C : Type} [AddCommGroup C] (exp : ℂ →+ C) (f : C → ℂ)

noncomputable def regularEval (x : C) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) (fun v => f (x + exp v))

theorem regularEval_continuousAt {z : ℂ} {g : ℂ → ℂ}
    (hg : ContinuousAt g z) (he : ∀ w, w ≠ z → g w = f (exp w)) :
    regularEval exp f (exp z) = g z := by
  have ht : Tendsto (fun v : ℂ => z + v) (𝓝[≠] 0) (𝓝 z) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := z)).add (show Tendsto (fun v : ℂ => v) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  apply Tendsto.limUnder_eq
  apply (hg.tendsto.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hn : v ≠ 0 := hv
  change g (z + v) = f (exp z + exp v)
  rw [he _ (by simpa using hn), map_add]

theorem entry75EvalLimit {z a : ℂ}
    (h : ∃ c, HasDerivAt (Function.update (fun w => f (exp w)) z c) a z)
    (near : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun w => f (exp w)) w) :
    HasDerivAt (fun w => regularEval exp f (exp w)) a z := by
  obtain ⟨c,hc⟩ := h
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_nhdsWithin_iff.mp near] with w hw
  by_cases eq : w = z
  · subst w
    exact regularEval_continuousAt exp f hc.continuousAt
      (fun t ht => Function.update_of_ne ht _ _)
  · rw [Function.update_of_ne eq]
    exact regularEval_continuousAt exp f (hw eq).continuousAt (fun _ _ => rfl)

#print axioms entry75EvalLimit
end Q484.JointCrystal

