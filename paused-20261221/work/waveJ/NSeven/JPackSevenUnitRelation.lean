import JPackSevenChartUnit
import JPackSevenChartFlat
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_integral_relation {I V L O : Type} [CommRing V] [Field L] [CommRing O]
    (S : Set (I → V)) (ι : O →+* V) (v : V →+* L) (q : MvPolynomial I O)
    (hq : q ∈ RingHom.ker (n7_chart_map
      (((Ideal.Quotient.mk (integralChartIdeal S)).comp MvPolynomial.C).comp ι)
      (fun i : I => Ideal.Quotient.mk (integralChartIdeal S) (MvPolynomial.X i))))
    (a : I → V) (ha : a ∈ S) :
    n7_chart_map (v.comp ι) (fun i => v (a i)) q = 0 := by
  let D := integralChartIdeal S
  let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp ι
  let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
  let e := chartEval a D (integralChartIdeal_eval ha)
  have he : v.comp (e.comp (n7_chart_map c x)) = n7_chart_map (v.comp ι) (fun i => v (a i)) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp [n7_chart_map,c,e,chartEval_C]
    · intro i
      simp [n7_chart_map,x,e,chartEval_X]
  change n7_chart_map c x q = 0 at hq
  rw [← he,RingHom.comp_apply,RingHom.comp_apply,hq,map_zero,map_zero]

theorem n7_unit_chart_relation {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K O : Type} [Field K] [CommRing O] (ι : O →+* valuationSubring p L)
    (Y : Set (Spec (.of L) ⟶ space I K)) (y : Spec (.of L) ⟶ space I K) (hy : y ∈ Y)
    (j r : I) (hj : inChart y j) (a : I → valuationSubring p L)
    (ha : ∀ i, (a i : L) = affineCoord y j hj i) (ht : ‖(a r : L)‖ = 1)
    (q : MvPolynomial I O) :
    let S := {b : I → valuationSubring p L | ∃ y ∈ Y, ∃ hr : inChart y r,
      ∀ i, (b i : L) = affineCoord y r hr i}
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp ι
    let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    q ∈ RingHom.ker (n7_chart_map c x) →
      n7_chart_map ((valuationSubring p L).subtype.comp ι)
        (fun i => (a i : L) / (a r : L)) q = 0 := by
  intro S D c x hq
  have hn : (a r : L) ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)
  have hr := (affineCoord_ne y j hj r).mp ((ha r) ▸ hn)
  have he (i : I) : (a i : L) / (a r : L) = affineCoord y r hr i := by
    apply (div_eq_iff hn).mpr
    rw [ha,ha,mul_comm]
    exact affineCoord_mul y j r hj hr i
  let b : I → valuationSubring p L := fun i => ⟨(a i : L) / (a r : L),by
    change ‖(a i : L) / (a r : L)‖ ≤ 1
    rw [norm_div,ht,div_one]
    exact (a i).property⟩
  exact n7_integral_relation S ι (valuationSubring p L).subtype q hq b ⟨y,hy,hr,he⟩

end Q484.PackSeven
