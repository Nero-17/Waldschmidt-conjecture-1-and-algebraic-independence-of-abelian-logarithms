import Q484Recovery007
import JPackSevenZeroChart
import JPackSevenChartPoint
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n7_recovery009_chart_zero
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) (π : n7_integer_ring M) (hirr : Irreducible π)
    {I K : Type} [Field K] (y : Spec (.of L) ⟶ space I K)
    (i j : I) (hj : inChart y j) (S : Set (I → valuationSubring p L))
    (a : I → valuationSubring p L) (ha : a ∈ S)
    (hcoord : ∀ k, (a k : L) = affineCoord y j hj k) :
    let O := n7_integer_ring M
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
    let R := N7ChartRing c x
    let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
    let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c x)
    let J := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z)))
    n7_reduction_sup F J = n7_ideal_distance F J ∧
    (n7_reduction_sup F J = 0 ↔ a i = 0) ∧
    (n7_reduction_sup F J = 0 ↔ ¬ inChart y i) ∧
    ∀ k : ℕ, ∀ q : Fin (k+1) → R, Ideal.span (Set.range q) = J →
      ∃ l, n7_reduction_sup F J = ‖(F (q l) : L)‖ := by
  intro O D c x R z F J
  obtain ⟨_,hz,hpos,_⟩ := n7_chart_point_coefficient_coordinate M π hirr S a ha i
  have ht : F (algebraMap O R π) ≠ 0 := by
    intro h
    exact (norm_pos_iff.mp hpos) (congrArg (fun u : valuationSubring p L => (u : L)) h)
  have he : (F z : L) = affineCoord y j hj i :=
    (congrArg (fun u : valuationSubring p L => (u : L)) hz).trans (hcoord i)
  refine ⟨n7_reduction_normalized F J,?_,n7_zero_off_chart y i j hj F _ z ht he,?_⟩
  · exact (n7_saturated_zero F _ z ht).trans (by rw [hz])
  · intro k q hq
    exact ((n7_recovery007_normalization J q hq (fun _ => F)).1 0).2

end Q484.PackSeven
