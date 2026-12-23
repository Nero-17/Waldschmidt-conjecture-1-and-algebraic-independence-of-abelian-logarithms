import Q484Recovery010
import JPackSevenNonunitRelation
import JPackSevenIntegralSeparation
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem n7_recovery015_overlap
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K O : Type} [Field K] [CommRing O] (ι : O →+* valuationSubring p L)
    (Y : Set (Spec (.of L) ⟶ space I K)) (j r : I) :
    let S := fun t => {b : I → valuationSubring p L | ∃ y ∈ Y, ∃ h : inChart y t,
      ∀ i, (b i : L) = affineCoord y t h i}
    let D := fun t => integralChartIdeal (S t)
    let c := fun t => ((Ideal.Quotient.mk (D t)).comp MvPolynomial.C).comp ι
    let x := fun t (i : I) => Ideal.Quotient.mk (D t) (MvPolynomial.X i)
    let v := (valuationSubring p L).subtype
    let R := N7ChartRing (c j) (x j)
    let z : I → R := fun i => Ideal.Quotient.mk (RingHom.ker (n7_chart_map (c j) (x j))) (MvPolynomial.X i)
    let m := algebraMap R (Localization.Away (z r))
    (∀ y ∈ Y, ∀ hj : inChart y j, (∀ k, ‖affineCoord y j hj k‖ ≤ 1) →
      ‖affineCoord y j hj r‖ < 1 → ∀ hr : inChart y r,
      n7_polynomial_point (v.comp ι) (affineCoord y r hr) ∈ closure
        ((fun b : I → valuationSubring p L =>
          n7_polynomial_point (v.comp ι) (fun i => (b i : L))) '' S r)) →
    ∀ u : Localization.Away (z r), m (z r) * u = 1 →
    RingHom.ker (n7_chart_map (c r) (x r)) ≤
      RingHom.ker (n7_chart_map (m.comp (algebraMap O R)) (fun i => m (z i) * u)) := by
  intro S D c x v R z m hd u hu q hq
  let e := fun a : S j => v.comp ((chartEval a.val (D j) (integralChartIdeal_eval a.property)).comp
    (n7_chart_inclusion (c j) (x j)))
  have hs : ∀ b : R, (∀ a, e a b = 0) → b = 0 :=
    (n7_integral_chart_separation ι v (fun _ _ h => Subtype.ext h) (S j)).1
  apply n7_overlap_kernel e hs (z r) z (algebraMap O R) q u hu
  intro a ht
  have he (k : I) : e a (z k) = (a.val k : L) := by
    simp only [e,RingHom.comp_apply,z,n7_chart_coordinate]
    exact congrArg v (chartEval_X a.val (D j) (integralChartIdeal_eval a.property) k)
  have hc : (e a).comp (algebraMap O R) = v.comp ι := by
    ext b
    simp only [e,RingHom.comp_apply]
    rw [n7_chart_coefficient (c j) (x j) b]
    exact congrArg v (chartEval_C a.val (D j) (integralChartIdeal_eval a.property) (ι b))
  rw [he] at ht
  rw [hc]
  simp only [he]
  obtain ⟨y,hy,hj,ha⟩ := a.property
  apply n7_nonunit_chart_relation ι Y y hy j r hj a.val ha ht q hq
  intro hlt hr
  apply hd y hy hj _ _ hr
  · intro k
    rw [← ha k]
    exact (a.val k).property
  · rw [← ha r]
    exact hlt

end Q484.PackSeven
