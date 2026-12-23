import Q484Recovery030
import JPackSevenWeilMaximal
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem n7_recovery027_weil_chart
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K : Type} [Field K] [Fintype I]
    (y : Spec (.of L) ⟶ space I K) (i : I) (hi : inChart y i) :
    ∃ j, ∃ hj : inChart y j, ∃ a : I → valuationSubring p L,
      (∀ k, (a k : L) = affineCoord y j hj k) ∧
      (∀ k, ‖affineCoord y j hj k‖ ≤ 1) ∧
      let M := Finset.univ.sup' (show (Finset.univ : Finset I).Nonempty from
        ⟨j,Finset.mem_univ j⟩) (fun k => ‖affineCoord y j hj k‖)
      M = 1 ∧ 0 < ‖(a i : L)‖ ∧
      Real.log (M / ‖affineCoord y j hj i‖) = Real.log (1 / ‖(a i : L)‖) ∧
      0 ≤ Real.log (1 / ‖(a i : L)‖) := by
  obtain ⟨j,hj,a,_,ha,hm,hne,_⟩ := n7_recovery030_integral_chart_change (p := p) y i hi
  obtain ⟨hM,hpos,hlog⟩ := n7_weil_maximal_chart y i j hj hm hi
  refine ⟨j,hj,a,ha,hm,hM,norm_pos_iff.mpr hne,?_,?_⟩
  · rw [ha i]
    exact hlog
  · apply Real.log_nonneg
    rw [ha i]
    exact (le_div_iff₀ hpos).mpr (by rw [one_mul]; exact hm i)

end Q484.PackSeven
