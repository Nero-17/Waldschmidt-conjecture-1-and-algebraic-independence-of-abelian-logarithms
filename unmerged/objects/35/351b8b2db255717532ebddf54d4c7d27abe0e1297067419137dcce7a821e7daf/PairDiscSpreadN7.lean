import Q484.Tubes.LogLipschitz
import Q484.Readout.ChartOrbit

open CategoryTheory AlgebraicGeometry Filter Metric
open scoped CategoryTheory.MonObj Topology NNReal
namespace Q484.MovingCompare
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Arch Q484.TangentBase
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem pairDiscSpreadN7 {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {Idx : Type} [Fintype Idx] (proj : A.variety.left ⟶ space Idx K) (idx : Idx)
    (D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (eta R : ℝ), R ≤ 1 → B * R ≤ 4 * eta →
      ∀ y : fieldRows E.total ℂ, (∃ z : Fin n → ℂ, ‖z‖ ≤ D ∧ exp (t.symm z) = y) →
      8 * eta ≤ projectiveNorm (projectPoint E proj y) idx →
      ∀ w : Fin n → ℂ, ‖w‖ < R →
        4 * eta ≤ projectiveNorm (projectPoint E proj (y + exp (t.symm w))) idx := by
  obtain ⟨L,hL⟩ := log_lipschitz hexp t proj idx
    (isCompact_closedBall (0 : Fin n → ℂ) (D + 1))
  refine ⟨max 1 (L : ℝ), le_max_left _ _, ?_⟩
  intro eta R hR hbudget y hy hmargin w hw
  obtain ⟨z,hz,rfl⟩ := hy
  have hz' : z ∈ closedBall (0 : Fin n → ℂ) (D + 1) := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hw' : z + w ∈ closedBall (0 : Fin n → ℂ) (D + 1) := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add hz (hw.le.trans hR))
  have hd := hL.dist_le_mul z hz' (z + w) hw'
  have hd' : dist z (z + w) = ‖w‖ := by rw [dist_eq_norm, show z - (z + w) = -w by abel, norm_neg]
  rw [Real.dist_eq, hd', map_add, map_add] at hd
  have he := (le_abs_self _).trans (hd.trans
    ((mul_le_mul (le_max_right 1 (L : ℝ)) hw.le (norm_nonneg _) (by positivity)).trans hbudget))
  linarith only [he, hmargin]

end Q484.MovingCompare
#print axioms Q484.MovingCompare.pairDiscSpreadN7

