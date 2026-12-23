import Q484Recovery015
import JPackSevenChartUnit
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem n7_unit_overlap019 {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K O : Type} [Field K] [CommRing O] (ι : O →+* valuationSubring p L)
    (Y : Set (Spec (.of L) ⟶ space I K)) (y : Spec (.of L) ⟶ space I K) (hy : y ∈ Y)
    (j r : I) (hj : inChart y j) (a : I → valuationSubring p L)
    (ha : ∀ i, (a i : L) = affineCoord y j hj i) (ht : ‖(a r : L)‖ = 1) :
    let S := {b : I → valuationSubring p L | ∃ z ∈ Y, ∃ h : inChart z r,
      ∀ i, (b i : L) = affineCoord z r h i}
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp ι
    let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    let v := (valuationSubring p L).subtype
    ∃ (hr : inChart y r) (b : I → valuationSubring p L) (u : (valuationSubring p L)ˣ),
      b ∈ S ∧ (u : valuationSubring p L) = a r ∧ (↑u⁻¹ : valuationSubring p L) = b j ∧
      (∀ i, (b i : L) = affineCoord y r hr i ∧ ‖(a i : L)‖ = ‖(b i : L)‖) ∧
      n7_polynomial_point (v.comp ι) (affineCoord y r hr) ∈
        closure (Set.image (fun d : I → valuationSubring p L =>
          n7_polynomial_point (v.comp ι) (fun i => (d i : L))) S) ∧
      ∀ q ∈ RingHom.ker (n7_chart_map c x),
        n7_chart_map (v.comp ι) (fun i => (a i : L) / (a r : L)) q = 0 := by
  intro S D c x v
  have hn : (a r : L) ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)
  have hr := (affineCoord_ne y j hj r).mp (by rw [← ha]; exact hn)
  let b : I → valuationSubring p L := fun i => ⟨(a i : L) / (a r : L), by
    change ‖(a i : L) / (a r : L)‖ ≤ 1
    rw [norm_div,ht,div_one]
    exact (a i).property⟩
  have hb (i : I) : (b i : L) = affineCoord y r hr i := by
    apply (div_eq_iff hn).mpr
    rw [ha,ha,mul_comm]
    exact affineCoord_mul y j r hj hr i
  have hs : b ∈ S := ⟨y,hy,hr,hb⟩
  obtain ⟨u,hu,hjinv,_,hcoord⟩ := n7_chart_unit y j r hj hr a b ha hb
  refine ⟨hr,b,u,hs,hu,hjinv,fun i => ⟨hb i,(hcoord i).2.2⟩,?_,?_⟩
  · exact subset_closure ⟨b,hs,congrArg (n7_polynomial_point (v.comp ι)) (funext hb)⟩
  · intro q hq
    exact n7_integral_relation S ι v q hq b hs
end Q484.PackSeven
