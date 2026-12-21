import Mathlib

open Filter Topology
namespace Q484.Height.MarkedProjection

variable {I : Type*} {K : I → Type*} [Finite I] [∀ i, Finite (K i)]
  {E : Type*} [TopologicalSpace E]

/-- The unshifted factor is checked even when the corresponding set of shifts
is empty. All factors share one neighbourhood. -/
theorem frameSafe (S X : ℂ → ℂ) (z : I → E → ℂ) (q : ∀ i, K i → ℂ) (p : E)
    (hS : Continuous S) (hX : ∀ i, ContinuousAt X (z i p))
    (hz : ∀ i, ContinuousAt (z i) p)
    (h₀ : ∀ i, S (z i p) ≠ 0)
    (h₁ : ∀ i j, S (z i p + q i j) ≠ 0)
    (h₂ : ∀ i j, X (z i p) - X (q i j) ≠ 0) :
    ∀ᶠ w in 𝓝 p, (∀ i, S (z i w) ≠ 0) ∧
      (∀ i j, S (z i w + q i j) ≠ 0) ∧
      (∀ i j, X (z i w) - X (q i j) ≠ 0) := by
  refine Eventually.and (eventually_all.mpr fun i => ?_) (Eventually.and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_))
  · exact (hS.continuousAt.comp (hz i)).eventually_ne (h₀ i)
  · have hc : ContinuousAt (fun w => z i w + q i j) p := (hz i).add continuousAt_const
    exact (hS.continuousAt.comp hc).eventually_ne (h₁ i j)
  · have hc : ContinuousAt (fun w => X (z i w) - X (q i j)) p :=
      ((hX i).comp (hz i)).sub continuousAt_const
    exact hc.eventually_ne (h₂ i j)

theorem frameSafeAlong (S X : ℂ → ℂ) (z : I → E → ℂ) (q : ∀ i, K i → ℂ)
    (p : E) (γ : ℂ → E) (hγ : ContinuousAt γ 0) (hp : γ 0 = p)
    (hS : Continuous S) (hX : ∀ i, ContinuousAt X (z i p))
    (hz : ∀ i, ContinuousAt (z i) p)
    (h₀ : ∀ i, S (z i p) ≠ 0)
    (h₁ : ∀ i j, S (z i p + q i j) ≠ 0)
    (h₂ : ∀ i j, X (z i p) - X (q i j) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), (∀ i, S (z i (γ t)) ≠ 0) ∧
      (∀ i j, S (z i (γ t) + q i j) ≠ 0) ∧
      (∀ i j, X (z i (γ t)) - X (q i j) ≠ 0) := by
  subst p
  exact hγ.tendsto.eventually (frameSafe S X z q _ hS hX hz h₀ h₁ h₂)

#print axioms frameSafe
#print axioms frameSafeAlong
end Q484.Height.MarkedProjection
