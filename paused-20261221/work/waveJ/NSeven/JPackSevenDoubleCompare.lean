import JPackSevenChartUnit
import JPackSevenChartUniform
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) (π : n7_integer_ring M) {I : Type} [Fintype I]

noncomputable def n7_dm_dist (S : Set (I → valuationSubring p L)) (i : I)
    (a : I → valuationSubring p L) (ha : a ∈ S) : ℝ :=
  let O := n7_integer_ring M
  let D := integralChartIdeal S
  let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
  let x := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
  let R := N7ChartRing c x
  let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
  let J := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z)))
  let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c x)
  n7_reduction_sup F J

theorem n7_dm_compare (hirr : Irreducible π) [IsDedekindDomain (n7_integer_ring M)]
    {K : Type} [Field K] (S T : Set (I → valuationSubring p L)) (i : I) :
    ∃ N₁ N₂ : ℕ, ∀ (y : Spec (.of L) ⟶ space I K) (j r : I)
      (hj : inChart y j) (hr : inChart y r) (a b : I → valuationSubring p L)
      (ha : a ∈ S) (hb : b ∈ T),
      (∀ t, (a t : L) = affineCoord y j hj t) →
      (∀ t, (b t : L) = affineCoord y r hr t) →
      ‖(n7_integer_map M π : L)‖ ^ N₁ * n7_dm_dist M π S i a ha ≤ n7_dm_dist M π T i b hb ∧
      ‖(n7_integer_map M π : L)‖ ^ N₂ * n7_dm_dist M π T i b hb ≤ n7_dm_dist M π S i a ha := by
  obtain ⟨N₁,h₁⟩ := n7_chart_point_uniform_distance M π hirr S i
  obtain ⟨N₂,h₂⟩ := n7_chart_point_uniform_distance M π hirr T i
  refine ⟨N₁,N₂,?_⟩
  intro y j r hj hr a b ha hb hca hcb
  obtain ⟨_,_,_,_,hu⟩ := n7_chart_unit y j r hj hr a b hca hcb
  have he := (hu i).2.2
  exact ⟨(h₁ a ha).2.trans (he.le.trans (h₂ b hb).1),
    (h₂ b hb).2.trans (he.ge.trans (h₁ a ha).1)⟩
end Q484.PackSeven
