import JPackSevenChartUnit
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false

theorem n7_weil_maximal_chart {K L I : Type} [Field K] [NontriviallyNormedField L] [Fintype I]
    (y : Spec (.of L) ⟶ space I K) (i j : I) (hj : inChart y j)
    (hmax : ∀ k, ‖affineCoord y j hj k‖ ≤ 1) (hi : inChart y i) :
    let h : (Finset.univ : Finset I).Nonempty := ⟨j,Finset.mem_univ j⟩
    let M := Finset.univ.sup' h (fun k => ‖affineCoord y j hj k‖)
    M = 1 ∧ 0 < ‖affineCoord y j hj i‖ ∧
      Real.log (M / ‖affineCoord y j hj i‖) = Real.log (1 / ‖affineCoord y j hj i‖) := by
  intro h M
  have hm : M = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le h _ (fun k _ => hmax k)
    · have hle := Finset.le_sup' (fun k => ‖affineCoord y j hj k‖) (Finset.mem_univ j)
      rw [affineCoord_self,norm_one] at hle
      exact hle
  exact ⟨hm,norm_pos_iff.mpr ((affineCoord_ne y j hj i).mpr hi),by rw [hm]⟩

end Q484.PackSeven

