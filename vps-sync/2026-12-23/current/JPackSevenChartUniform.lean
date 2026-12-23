import JPackSevenChartPoint
import JPackSevenTwoSided
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_chart_point_uniform_distance
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) (π : n7_integer_ring M) (hirr : Irreducible π)
    [IsDedekindDomain (n7_integer_ring M)] {I : Type} [Fintype I] (S : Set (I → valuationSubring p L))
    (i : I) :
    let O := n7_integer_ring M
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
    let R := N7ChartRing c x
    let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
    let J := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z)))
    ∃ N : ℕ, ∀ (a : I → valuationSubring p L) (ha : a ∈ S),
      let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c x)
      ‖(a i : L)‖ ≤ n7_reduction_sup F J ∧
      ‖(n7_integer_map M π : L)‖ ^ N * n7_reduction_sup F J ≤ ‖(a i : L)‖ := by
  intro O D c x R z J
  letI : IsNoetherianRing R := n7_chart_noetherian c x
  obtain ⟨N,hN⟩ := n7_distance_two_sided p L (algebraMap O R π) z
  refine ⟨N,?_⟩
  intro a ha F
  have hpoint := n7_chart_point_coefficient_coordinate M π hirr S a ha i
  have hcoeff : F (algebraMap O R π) = n7_integer_map M π := hpoint.1
  have hcoord : F z = a i := hpoint.2.1
  have hbound := hN F
  rw [hcoeff,hcoord] at hbound
  exact hbound

end Q484.PackSeven
