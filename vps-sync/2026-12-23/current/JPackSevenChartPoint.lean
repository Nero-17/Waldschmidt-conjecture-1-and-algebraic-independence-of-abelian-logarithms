import JPackSevenOffSequence
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_chart_point_coefficient_coordinate
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) (π : n7_integer_ring M) (hirr : Irreducible π)
    {I : Type} (S : Set (I → valuationSubring p L)) (a : I → valuationSubring p L)
    (ha : a ∈ S) (i : I) :
    let O := n7_integer_ring M
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
    let R := N7ChartRing c x
    let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
    let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c x)
    F (algebraMap O R π) = n7_integer_map M π ∧ F z = a i ∧
    0 < ‖(F (algebraMap O R π) : L)‖ ∧ ‖(F (algebraMap O R π) : L)‖ < 1 := by
  intro O D c x R z F
  have hcoeff : F (algebraMap O R π) = n7_integer_map M π := by
    change chartEval a D (integralChartIdeal_eval ha)
      (n7_chart_inclusion c x (algebraMap O R π)) = n7_integer_map M π
    rw [n7_chart_coefficient c x π]
    exact chartEval_C a D (integralChartIdeal_eval ha) (n7_integer_map M π)
  have hcoord : F z = a i := by
    change chartEval a D (integralChartIdeal_eval ha) (n7_chart_inclusion c x
      (Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i))) = a i
    rw [n7_chart_coordinate c x i]
    exact chartEval_X a D (integralChartIdeal_eval ha) i
  refine ⟨hcoeff,hcoord,?_⟩
  rw [hcoeff]
  obtain ⟨hne,hlt⟩ := n7_integer_small M π hirr
  exact ⟨norm_pos_iff.mpr hne,hlt⟩

end Q484.PackSeven
