import JPackSevenUnitRelation
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def n7_polynomial_point {I L O : Type} [Field L] [CommRing O] (c : O →+* L) (a : I → L) :
    PrimeSpectrum (MvPolynomial I O) :=
  ⟨RingHom.ker (n7_chart_map c a),by
    constructor
    · intro h
      have h1 : (1 : MvPolynomial I O) ∈ RingHom.ker (n7_chart_map c a) := by rw [h]; trivial
      change n7_chart_map c a 1 = 0 at h1
      exact one_ne_zero ((map_one _).symm.trans h1)
    · intro x y hxy
      change n7_chart_map c a (x * y) = 0 at hxy
      rw [map_mul] at hxy
      exact mul_eq_zero.mp hxy⟩

theorem n7_relation_of_closure {I V L O : Type} [CommRing V] [Field L] [CommRing O]
    (S : Set (I → V)) (ι : O →+* V) (v : V →+* L) (q : MvPolynomial I O)
    (hq : q ∈ RingHom.ker (n7_chart_map
      (((Ideal.Quotient.mk (integralChartIdeal S)).comp MvPolynomial.C).comp ι)
      (fun i : I => Ideal.Quotient.mk (integralChartIdeal S) (MvPolynomial.X i))))
    (a : I → L)
    (hd : n7_polynomial_point (v.comp ι) a ∈ closure
      ((fun b : I → V => n7_polynomial_point (v.comp ι) (fun i => v (b i))) '' S)) :
    n7_chart_map (v.comp ι) a q = 0 := by
  have hsub : ((fun b : I → V => n7_polynomial_point (v.comp ι) (fun i => v (b i))) '' S) ⊆
      PrimeSpectrum.zeroLocus ({q} : Set (MvPolynomial I O)) := by
    rintro _ ⟨b,hb,rfl⟩
    change ({q} : Set (MvPolynomial I O)) ⊆ _
    exact Set.singleton_subset_iff.mpr (n7_integral_relation S ι v q hq b hb)
  have h := closure_minimal hsub (PrimeSpectrum.isClosed_zeroLocus _) hd
  exact h (Set.mem_singleton q)

theorem n7_nonunit_chart_relation {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K O : Type} [Field K] [CommRing O] (ι : O →+* valuationSubring p L)
    (Y : Set (Spec (.of L) ⟶ space I K)) (y : Spec (.of L) ⟶ space I K) (hy : y ∈ Y)
    (j r : I) (hj : inChart y j) (a : I → valuationSubring p L)
    (ha : ∀ i, (a i : L) = affineCoord y j hj i) (ht : (a r : L) ≠ 0)
    (q : MvPolynomial I O) :
    let S := {b : I → valuationSubring p L | ∃ y ∈ Y, ∃ hr : inChart y r,
      ∀ i, (b i : L) = affineCoord y r hr i}
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp ι
    let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    let v := (valuationSubring p L).subtype
    q ∈ RingHom.ker (n7_chart_map c x) →
    (‖(a r : L)‖ < 1 → ∀ hr : inChart y r,
      n7_polynomial_point (v.comp ι) (affineCoord y r hr) ∈ closure
        ((fun b : I → valuationSubring p L =>
          n7_polynomial_point (v.comp ι) (fun i => (b i : L))) '' S)) →
    n7_chart_map (v.comp ι) (fun i => (a i : L) / (a r : L)) q = 0 := by
  intro S D c x v hq hd
  rcases lt_or_eq_of_le (show ‖(a r : L)‖ ≤ 1 from (a r).property) with hlt | heq
  · have hr : inChart y r := (affineCoord_ne y j hj r).mp (by rw [← ha]; exact ht)
    have he : (fun i => (a i : L) / (a r : L)) = affineCoord y r hr := by
      funext i
      apply (div_eq_iff ht).mpr
      rw [ha,ha,mul_comm]
      exact affineCoord_mul y j r hj hr i
    rw [he]
    exact n7_relation_of_closure S ι v q hq _ (hd hlt hr)
  · exact n7_unit_chart_relation ι Y y hy j r hj a ha heq q hq

end
end Q484.PackSeven

