import JPackSevenBaseChart
import JMGeoChartActual
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_chart_unit {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K : Type} [Field K] (y : Spec (.of L) ⟶ space I K) (j r : I)
    (hj : inChart y j) (hr : inChart y r)
    (a b : I → valuationSubring p L)
    (ha : ∀ i, (a i : L) = affineCoord y j hj i)
    (hb : ∀ i, (b i : L) = affineCoord y r hr i) :
    ∃ u : (valuationSubring p L)ˣ,
      (u : valuationSubring p L) = a r ∧ (↑u⁻¹ : valuationSubring p L) = b j ∧
      ‖((u : valuationSubring p L) : L)‖ = 1 ∧
      ∀ i, a i = (u : valuationSubring p L) * b i ∧
        b i = (↑u⁻¹ : valuationSubring p L) * a i ∧ ‖(a i : L)‖ = ‖(b i : L)‖ := by
  have hab (i : I) : a i = a r * b i := by
    apply Subtype.ext
    change (a i : L) = (a r : L) * (b i : L)
    rw [ha,ha,hb]
    exact affineCoord_mul y j r hj hr i
  have hba (i : I) : b i = b j * a i := by
    apply Subtype.ext
    change (b i : L) = (b j : L) * (a i : L)
    rw [hb,hb,ha]
    exact affineCoord_mul y r j hr hj i
  have hunit : a r * b j = 1 := by
    rw [← hab j]
    exact Subtype.ext ((ha j).trans (affineCoord_self y j hj))
  have hn : ‖(a r : L)‖ = 1 := by
    apply le_antisymm (a r).property
    have hmul : (a r : L) * (b j : L) = 1 :=
      congrArg (fun t : valuationSubring p L => (t : L)) hunit
    calc
      (1 : ℝ) = ‖(a r : L) * (b j : L)‖ := by rw [hmul,norm_one]
      _ ≤ ‖(a r : L)‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (b j).property
  refine ⟨⟨a r,b j,hunit,(mul_comm _ _).trans hunit⟩,rfl,rfl,hn,fun i => ⟨hab i,hba i,?_⟩⟩
  rw [hab i]
  change ‖(a r : L) * (b i : L)‖ = ‖(b i : L)‖
  rw [norm_mul,hn,one_mul]

end Q484.PackSeven
