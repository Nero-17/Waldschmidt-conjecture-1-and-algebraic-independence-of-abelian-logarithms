import Q484Recovery009
import JPackSevenUnitExtension
import JPackSevenChartPoint
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n7_recovery012_distance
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
    ∃ F : Localization.Away (z r) →+* valuationSubring p L, F.comp m = f ∧
      (∀ d : Submonoid.powers (z r), ‖(F (m d.val) : L)‖ = 1) ∧
      (∀ J : Ideal R, n7_reduction_sup F (Ideal.map m J) ≤ n7_reduction_sup f J ∧
        n7_reduction_sup f J ≤ n7_reduction_sup F (Ideal.map m J)) ∧
      (n7_reduction_sup F (Ideal.map m (JPGeoSatIdeal t
        (Ideal.span (Set.range (fun _ : Unit => z i))))) = 0 ↔ ¬ inChart y i) := by
  intro D c x R z f m t
  obtain ⟨u,hu,_,hn,_⟩ := n7_chart_unit y j r hj hr a b ha hb
  have hz : f (z r) = a r := (n7_chart_point_coefficient_coordinate M π hirr S a hs r).2.1
  have ht : f t = n7_integer_map M π := (n7_chart_point_coefficient_coordinate M π hirr S a hs i).1
  have hunit : IsUnit (f (z r)) := ⟨u,hu.trans hz.symm⟩
  obtain ⟨F,hF,huniq⟩ := n7_unit_extension f (z r) hunit
  have he (w : R) : F (m w) = f w := DFunLike.congr_fun hF w
  have hnorm : ‖(F (m (z r)) : L)‖ = 1 := by rw [he,hz,← hu]; exact hn
  have hpowers (d : Submonoid.powers (z r)) : ‖(F (m d.val) : L)‖ = 1 := by
    obtain ⟨d,hd⟩ := d
    obtain ⟨n,rfl⟩ := hd
    change ‖(F (m (z r ^ n)) : L)‖ = 1
    rw [map_pow,map_pow]
    change ‖(F (m (z r)) : L) ^ n‖ = 1
    rw [norm_pow,hnorm,one_pow]
  have heq (J : Ideal R) : n7_reduction_sup F (Ideal.map m J) = n7_reduction_sup f J :=
    (n7_localize_distance (Submonoid.powers (z r)) F J hpowers).trans
      (congrArg (fun g : R →+* valuationSubring p L => n7_reduction_sup g J) hF)
  refine ⟨F,hF,hpowers,fun J => ⟨(heq J).le,(heq J).ge⟩,?_⟩
  rw [heq]
  exact (n7_recovery009_chart_zero M π hirr y i j hj S a hs ha).2.2.1

end Q484.PackSeven
