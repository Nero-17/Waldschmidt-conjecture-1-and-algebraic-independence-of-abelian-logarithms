import JMapSevenN7UniformReductionRadius
import JMapSevenN7ReductionSchemeRadius

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Main Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

/-- On every maximal chart the same exponent controls the threshold for
the reduction to factor through the saturated closed subscheme over O. -/
theorem n7IntegralSchemeThreshold {K : Type} [Field K] [Algebra K L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L] (π : n7_integer_ring M) (hirr : Irreducible π)
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (i : I) :
    let S := fun j : I => {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
    ∃ N : ℕ, ∀ (P : A.pointsOver L) (x : I → L), Normalized (P.toMul.left ≫ f) x →
      ∀ j : I, ‖x j‖ = 1 →
      ∃ (hj : inChart (P.toMul.left ≫ f) j) (a : I → valuationSubring p L) (ha : a ∈ S j),
      (∀ k, (a k : L) = affineCoord (P.toMul.left ≫ f) j hj k) ∧
      (∀ k, ‖(a k : L)‖ = ‖x k‖) ∧
      let O := n7_integer_ring M
      let D := integralChartIdeal (S j)
      let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
      let X := fun t : I => Ideal.Quotient.mk D (MvPolynomial.X t)
      let B := N7ChartRing c X
      let z := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c X)) (MvPolynomial.X i)
      let J := JPGeoSatIdeal (algebraMap O B π) (Ideal.span (Set.range (fun _ : Unit => z)))
      let F := (chartEval a D (integralChartIdeal_eval ha)).comp (n7_chart_inclusion c X)
      let lift := fun (ε : ℝ) (hε : 0 < ε) =>
        let T := Q484.Local.reductionIdeal (valuationSubring p L) (fun b => b.property)
          (local_norm p L).2.1 ε hε
        N7SchemeLift J ((Ideal.Quotient.mk T).comp F)
          ((Ideal.Quotient.mk T).comp (n7_integer_map M))
      let r := sInf (insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧ lift ε hε})
      F.comp (algebraMap O B) = n7_integer_map M ∧
      r = n7_reduction_sup F J ∧
      ‖x i‖ ≤ r ∧ ‖(n7_integer_map M π : L)‖ ^ N * r ≤ ‖x i‖ ∧
      (r = 0 ↔ ¬ inChart (P.toMul.left ≫ f) i) ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        (lift ε hε ↔ r < ε) ∧
        (‖x i‖ < ‖(n7_integer_map M π : L)‖ ^ N * ε → lift ε hε) ∧
        (lift ε hε → ‖x i‖ < ε) := by
  classical
  intro S
  obtain ⟨N,uniform⟩ := n7UniformReductionRadius M π hirr A f hproj i
  refine ⟨N,?_⟩
  intro P x hx j hj
  obtain ⟨chart,a,ha,coords,norms,lower,upper,zero⟩ := uniform P x hx j hj
  refine ⟨chart,a,ha,coords,norms,?_⟩
  intro O D c X B z J F lift r
  letI : IsDiscreteValuationRing (n7_integer_ring M) := n7_integer_dvr M
  letI : IsNoetherianRing B := n7_chart_noetherian c X
  have fg : J.FG := IsNoetherian.noetherian J
  have coeff : F.comp (algebraMap O B) = n7_integer_map M := by
    apply RingHom.ext
    intro b
    change chartEval a D (integralChartIdeal_eval ha)
      (n7_chart_inclusion c X (algebraMap O B b)) = n7_integer_map M b
    rw [n7_chart_coefficient c X b]
    exact chartEval_C a D (integralChartIdeal_eval ha) (n7_integer_map M b)
  have scheme : r = n7_reduction_sup F J := n7ReductionSchemeRadius M F coeff J fg
  have same := (n7ReductionQuotientRadius F J fg).trans scheme.symm
  have lo : ‖x i‖ ≤ r := lower.trans_eq same
  have hi : ‖(n7_integer_map M π : L)‖ ^ N * r ≤ ‖x i‖ := by
    rw [← same]
    exact upper
  have vanish : r = 0 ↔ ¬ inChart (P.toMul.left ≫ f) i := by
    rw [← same]
    exact zero
  refine ⟨coeff,scheme,lo,hi,vanish,?_⟩
  intro ε hε _
  have crit : lift ε hε ↔ r < ε := by
    rw [scheme]
    exact (n7ReductionSchemeIff M F coeff J fg ε hε).2.2.2.2
  refine ⟨crit,?_,fun h => lo.trans_lt (crit.mp h)⟩
  intro small
  exact crit.mpr (lt_of_mul_lt_mul_left (hi.trans_lt small) (pow_nonneg (norm_nonneg _) _))

#print axioms n7IntegralSchemeThreshold
end
end Q484.PackSeven
