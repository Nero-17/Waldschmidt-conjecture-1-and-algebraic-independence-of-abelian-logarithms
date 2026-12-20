import Mathlib

open Filter Topology
namespace Q484.Height.MarkedProjection

variable {I : Type*} {K : I → Type*} [Finite I] [∀ i, Finite (K i)]
  {E : Type*} [TopologicalSpace E]

/-- The unshifted factor is checked even when the corresponding set of shifts
is empty. All factors share one neighbourhood. -/
theorem frameManySafe (S X : I → ℂ → ℂ) (z : I → E → ℂ) (q : ∀ i, K i → ℂ) (p : E)
    (hS : ∀ i, Continuous (S i)) (hX : ∀ i, ContinuousAt (X i) (z i p))
    (hz : ∀ i, ContinuousAt (z i) p)
    (h₀ : ∀ i, S i (z i p) ≠ 0)
    (h₁ : ∀ i j, S i (z i p + q i j) ≠ 0)
    (h₂ : ∀ i j, X i (z i p) - X i (q i j) ≠ 0) :
    ∀ᶠ w in 𝓝 p, (∀ i, S i (z i w) ≠ 0) ∧
      (∀ i j, S i (z i w + q i j) ≠ 0) ∧
      (∀ i j, X i (z i w) - X i (q i j) ≠ 0) := by
  refine Eventually.and (eventually_all.mpr fun i => ?_) (Eventually.and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_))
  · exact ((hS i).continuousAt.comp (hz i)).eventually_ne (h₀ i)
  · have hc : ContinuousAt (fun w => z i w + q i j) p := (hz i).add continuousAt_const
    exact ((hS i).continuousAt.comp hc).eventually_ne (h₁ i j)
  · have hc : ContinuousAt (fun w => X i (z i w) - X i (q i j)) p :=
      ((hX i).comp (hz i)).sub continuousAt_const
    exact hc.eventually_ne (h₂ i j)

theorem frameManySafeAlong (S X : I → ℂ → ℂ) (z : I → E → ℂ) (q : ∀ i, K i → ℂ)
    (p : E) (γ : ℂ → E) (hγ : ContinuousAt γ 0) (hp : γ 0 = p)
    (hS : ∀ i, Continuous (S i)) (hX : ∀ i, ContinuousAt (X i) (z i p))
    (hz : ∀ i, ContinuousAt (z i) p)
    (h₀ : ∀ i, S i (z i p) ≠ 0)
    (h₁ : ∀ i j, S i (z i p + q i j) ≠ 0)
    (h₂ : ∀ i j, X i (z i p) - X i (q i j) ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), (∀ i, S i (z i (γ t)) ≠ 0) ∧
      (∀ i j, S i (z i (γ t) + q i j) ≠ 0) ∧
      (∀ i j, X i (z i (γ t)) - X i (q i j) ≠ 0) := by
  subst p
  exact hγ.tendsto.eventually (frameManySafe S X z q _ hS hX hz h₀ h₁ h₂)

#print axioms frameManySafe
#print axioms frameManySafeAlong
end Q484.Height.MarkedProjection
