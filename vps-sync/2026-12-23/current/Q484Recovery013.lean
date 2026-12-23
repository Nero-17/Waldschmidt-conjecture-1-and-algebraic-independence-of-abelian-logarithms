import Q484Recovery010
import JPackSevenUnitExtension
import JPackSevenChartPoint
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n7_recovery013_extend
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) (π : n7_integer_ring M) (hirr : Irreducible π)
    {I K : Type} [Field K] (y : Spec (.of L) ⟶ space I K)
    (i j r : I) (hj : inChart y j) (hr : inChart y r)
    (S : Set (I → valuationSubring p L)) (a b : I → valuationSubring p L) (hs : a ∈ S)
    (ha : ∀ k, (a k : L) = affineCoord y j hj k)
    (hb : ∀ k, (b k : L) = affineCoord y r hr k) :
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let x := fun k : I => Ideal.Quotient.mk D (MvPolynomial.X k)
    let R := N7ChartRing c x
    let z := fun k : I => Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X k)
    let f := (chartEval a D (integralChartIdeal_eval hs)).comp (n7_chart_inclusion c x)
    let m := algebraMap R (Localization.Away (z r))
    let t := algebraMap (n7_integer_ring M) R π
    IsUnit (f (z r)) ∧ ∃! F : Localization.Away (z r) →+* valuationSubring p L,
      F.comp m = f ∧ F (m t) = n7_integer_map M π ∧
      n7_reduction_sup F (JPGeoSatIdeal (m t) (Ideal.span (Set.range (fun _ : Unit => m (z i))))) =
        n7_reduction_sup f (JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => z i)))) := by
  intro D c x R z f m t
  obtain ⟨u,hu,_,hn,_⟩ := n7_chart_unit y j r hj hr a b ha hb
  have hz : f (z r) = a r := (n7_chart_point_coefficient_coordinate M π hirr S a hs r).2.1
  have ht : f t = n7_integer_map M π := (n7_chart_point_coefficient_coordinate M π hirr S a hs i).1
  have hunit : IsUnit (f (z r)) := ⟨u,hu.trans hz.symm⟩
  obtain ⟨F,hF,huniq⟩ := n7_unit_extension f (z r) hunit
  have he (w : R) : F (m w) = f w := DFunLike.congr_fun hF w
  have hnorm : ‖(F (m (z r)) : L)‖ = 1 := by rw [he,hz,← hu]; exact hn
  refine ⟨hunit,F,⟨hF,(he t).trans ht,?_⟩,fun G hG => huniq G hG.1⟩
  exact (n7_overlap_distance t (z i) (z r) F hnorm).trans (congrArg
    (fun g : R →+* valuationSubring p L =>
      n7_reduction_sup g (JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => z i))))) hF)

end Q484.PackSeven
