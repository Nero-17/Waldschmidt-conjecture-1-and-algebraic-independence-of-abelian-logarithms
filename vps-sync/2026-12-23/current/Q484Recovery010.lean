import Q484Recovery030
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem n7_recovery010_integral_overlap
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K : Type} [Field K] [Fintype I]
    (y : Spec (.of L) ⟶ space I K) (i : I) (hi : inChart y i) :
    ∃ j, ∃ hj : inChart y j, ∃ a : I → valuationSubring p L,
      (∀ k, (a k : L) = affineCoord y j hj k) ∧ (a i : L) ≠ 0 ∧
      ∀ r, ∀ hr : inChart y r, (∀ k, ‖affineCoord y r hr k‖ ≤ 1) →
        ∃ b : I → valuationSubring p L, (∀ k, (b k : L) = affineCoord y r hr k) ∧
        ∃ u : (valuationSubring p L)ˣ, (u : valuationSubring p L) = a r ∧
          (↑u⁻¹ : valuationSubring p L) = b j ∧
          ‖((u : valuationSubring p L) : L)‖ = 1 ∧
          (∀ k, a k = (u : valuationSubring p L) * b k ∧
            b k = (↑u⁻¹ : valuationSubring p L) * a k ∧ ‖(a k : L)‖ = ‖(b k : L)‖) ∧
          (b i : L) ≠ 0 ∧
          Real.log (1 / ‖affineCoord y j hj i‖) =
            Real.log (1 / ‖affineCoord y r hr i‖) := by
  obtain ⟨j,hj,a,_,ha,_,hne,_⟩ := n7_recovery030_integral_chart_change (p := p) y i hi
  refine ⟨j,hj,a,ha,hne,?_⟩
  intro r hr hmax
  let b : I → valuationSubring p L := fun k => ⟨affineCoord y r hr k,hmax k⟩
  have hb (k : I) : (b k : L) = affineCoord y r hr k := rfl
  obtain ⟨u,hu,hv,hunit,hall⟩ := n7_chart_unit y j r hj hr a b ha hb
  refine ⟨b,hb,u,hu,hv,hunit,hall,?_,?_⟩
  · exact norm_pos_iff.mp ((norm_pos_iff.mpr hne).trans_eq (hall i).2.2)
  · rw [← ha i,← hb i,(hall i).2.2]

end Q484.PackSeven
