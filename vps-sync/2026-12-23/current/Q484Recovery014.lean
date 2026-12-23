import Q484Recovery008
import Q484Recovery009
import JPackSevenSaturationPower
import JPackSevenReductionSup
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R] [IsNoetherianRing R]

theorem n7_recovery014_bounds (p : ℕ) [Fact p.Prime] (L : Type)
    [NontriviallyNormedField L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] [IsAlgClosed L] (π z : R) :
    let J := JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))
    ∃ N : ℕ, ∀ f : R →+* valuationSubring p L,
      ‖(f z : L)‖ ≤ n7_reduction_sup f J ∧
      ‖(f π : L)‖ ^ N * n7_reduction_sup f J ≤ ‖(f z : L)‖ := by
  intro J
  obtain ⟨N,hN,_⟩ := n7_recovery008_hyperplane (p := p) (L := L) π z
  obtain ⟨k,q,hq,hm⟩ := n7_generators J
  refine ⟨N,fun f => ?_⟩
  rw [n7_reduction_normalized]
  constructor
  · have hz : z ∈ J := by
      refine ⟨0,?_⟩
      rw [pow_zero,one_mul]
      exact Ideal.subset_span (show z ∈ Set.range (fun _ : Unit => z) from ⟨(),rfl⟩)
    unfold n7_ideal_distance
    apply le_csSup _ (show ‖(f z : L)‖ ∈ (fun x => ‖(f x : L)‖) '' (J : Set R) from ⟨z,hz,rfl⟩)
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (f x).property
  · rw [n7_distance_max f J q hq]
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => ‖(f (q i) : L)‖)
    obtain ⟨b,hb⟩ := hN (q i) (hm i)
    have he := congrArg f hb
    rw [map_mul,map_pow,map_mul] at he
    have hev : (f π : L) ^ N * (f (q i) : L) = (f z : L) * (f b : L) :=
      congrArg (fun v : valuationSubring p L => (v : L)) he
    rw [hi,← norm_pow,← norm_mul,hev,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (f b).property


theorem n7_recovery014_chart
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M] (π : n7_integer_ring M) (hirr : Irreducible π)
    {I K : Type} [Field K] [Fintype I] (S : Set (I → valuationSubring p L)) (i j : I) :
    let O := n7_integer_ring M
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
    let B := N7ChartRing c x
    let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
    let J := JPGeoSatIdeal (algebraMap O B π) (Ideal.span (Set.range (fun _ : Unit => z)))
    ∃ N : ℕ, ∀ (y : Spec (.of L) ⟶ space I K) (hj : inChart y j)
      (a : I → valuationSubring p L) (ha : a ∈ S),
      (∀ k, (a k : L) = affineCoord y j hj k) →
      let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c x)
      ‖(a i : L)‖ ≤ n7_reduction_sup F J ∧
      ‖(n7_integer_map M π : L)‖ ^ N * n7_reduction_sup F J ≤ ‖(a i : L)‖ ∧
      (n7_reduction_sup F J = 0 ↔ ¬ inChart y i) := by
  intro O D c x B z J
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  letI : IsNoetherianRing B := n7_chart_noetherian c x
  obtain ⟨N,hN⟩ := n7_recovery014_bounds p L (algebraMap O B π) z
  refine ⟨N,?_⟩
  intro y hj a ha he F
  have hπ : F (algebraMap O B π) = n7_integer_map M π :=
    (n7_chart_point_coefficient_coordinate M π hirr S a ha i).1
  have hz : F z = a i := (n7_chart_point_coefficient_coordinate M π hirr S a ha i).2.1
  have h := hN F
  rw [hπ,hz] at h
  exact ⟨h.1,h.2,(n7_recovery009_chart_zero M π hirr y i j hj S a ha he).2.2.1⟩

end Q484.PackSeven
