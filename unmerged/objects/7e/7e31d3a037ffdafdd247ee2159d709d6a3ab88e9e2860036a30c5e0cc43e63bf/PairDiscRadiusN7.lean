import Q484.JointCrystal.PairDiscSpreadN7
import Q484.Readout.ChartOrbit

open CategoryTheory AlgebraicGeometry Filter Metric
open scoped CategoryTheory.MonObj Topology NNReal
namespace Q484.MovingCompare
open Q484.Tubes Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Arch Q484.TangentBase
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

theorem pairDiscRadiusN7 {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) {n : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    {Idx : Type} [Fintype Idx] (proj : A.variety.left ⟶ space Idx K) (idx : Idx)
    (D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (eta M : ℝ), 0 < eta → 4 * eta ≤ 1 → B ≤ M →
      ∀ y : fieldRows E.total ℂ, (∃ z : Fin n → ℂ, ‖z‖ ≤ D ∧ exp (t.symm z) = y) →
      8 * eta ≤ projectiveNorm (projectPoint E proj y) idx →
      ∀ w : Fin n → ℂ, ‖w‖ < 4 * eta / M →
        4 * eta ≤ projectiveNorm (projectPoint E proj (y + exp (t.symm w))) idx := by
  obtain ⟨B,hB,h⟩ := pairDiscSpreadN7 hexp t proj idx D
  refine ⟨B,hB,?_⟩
  intro eta M he he' hm
  have hp : 0 < M := zero_lt_one.trans_le (hB.trans hm)
  apply h eta (4 * eta / M)
  · exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact he'.trans (hB.trans hm))
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hp).mpr (by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left hm (by positivity))

end Q484.MovingCompare
#print axioms Q484.MovingCompare.pairDiscRadiusN7
