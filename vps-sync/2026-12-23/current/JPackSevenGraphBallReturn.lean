import JPackSevenRadiusGraph
import JPackSevenGraphReturn

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart

namespace Q484.PackSeven

theorem n7_graph_ball_return {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {V G J H I K : Type} [NormedAddCommGroup V] [Fintype G] [Fintype J] [Field K]
    (P : G → J → MvPolynomial H L) (Y : V → J → L)
    (hY : ∀ k, ContinuousAt (fun z => Y z k) 0) {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (g : G) (x : H → L) (X : I → L)
      (Z : Spec (.of L) ⟶ space I K) (r i : I) (hr : inChart Z r) (z : V),
      ‖z‖ ≤ ρ → (∀ t, ‖x t‖ ≤ 1) → (∀ t, ‖affineCoord Z r hr t‖ ≤ 1) →
      X i * affineCoord Z r hr r - X r * affineCoord Z r hr i =
        ∑ k, MvPolynomial.eval x (P g k) * (Y z k - Y 0 k) →
      ‖X r‖ ≤ 1 → c ≤ ‖X i‖ →
      ∃ h : inChart Z i, ∀ t, ‖affineCoord Z i h t‖ ≤ 1 / c := by
  obtain ⟨ρ, hρ, hball⟩ :=
    n7_cross_uniform_closed_parameter (p := p) (H := I) P Y hY hc
  refine ⟨ρ, hρ, ?_⟩
  intro g x X Z r i hr z hz hx hu he hXr hXi
  have hunit : ‖affineCoord Z r hr r‖ = 1 := by
    rw [affineCoord_self Z r hr, norm_one]
  have hbound := hball g x X (affineCoord Z r hr) i r z hz hx he hunit hXr hXi
  exact n7_chart_change_radius Z r i hr hu hc hbound.1

end Q484.PackSeven
