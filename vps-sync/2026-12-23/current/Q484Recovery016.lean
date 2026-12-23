import Q484Recovery013
import Q484Recovery015
import JPackSevenLocalizeSat
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem n7_recovery016_unit {R : Type} [CommRing R] (π z t u : R) (hu : t * u = 1) :
    JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z))) =
    JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z * u))) := by
  have eq : Ideal.span (Set.range (fun _ : Unit => z)) =
      Ideal.span (Set.range (fun _ : Unit => z * u)) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_,rfl⟩
      have h := (Ideal.span (Set.range (fun _ : Unit => z * u))).mul_mem_right t
        (Ideal.subset_span (show z * u ∈ Set.range (fun _ : Unit => z * u) from ⟨(),rfl⟩))
      rwa [mul_assoc,mul_comm u t,hu,mul_one] at h
    · apply Ideal.span_le.mpr
      rintro _ ⟨_,rfl⟩
      exact (Ideal.span (Set.range (fun _ : Unit => z))).mul_mem_right u
        (Ideal.subset_span (show z ∈ Set.range (fun _ : Unit => z) from ⟨(),rfl⟩))
  rw [eq]

theorem n7_recovery016_overlap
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
      RingHom.ker (n7_chart_map (m.comp (algebraMap O R)) (fun i => m (z i) * u)) ∧
    ∀ (π : R) (i : I) (F : Localization.Away (z r) →+* valuationSubring p L),
      let J := JPGeoSatIdeal (m π) (Ideal.span (Set.range (fun _ : Unit => m (z i) * u)))
      Ideal.map m (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z i)))) = J ∧
      n7_reduction_sup F J =
        n7_reduction_sup F (JPGeoSatIdeal (m π) (Ideal.span (Set.range (fun _ : Unit => m (z i))))) := by
  intro S D c x v R z m hd u hu
  refine ⟨n7_recovery015_overlap ι Y j r hd u hu,?_⟩
  intro π i F J
  have eq := n7_recovery016_unit (m π) (m (z i)) (m (z r)) u hu
  exact ⟨(n7_overlap_hyperplane π (z i) (z r)).trans eq,congrArg (n7_reduction_sup F) eq.symm⟩

theorem n7_recovery016_distance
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
      ∀ u : Localization.Away (z r), m (z r) * u = 1 →
      n7_reduction_sup F (JPGeoSatIdeal (m t) (Ideal.span (Set.range (fun _ : Unit => m (z i) * u)))) =
      n7_reduction_sup f (JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => z i)))) := by
  intro D c x R z f m t
  obtain ⟨_,F,⟨hf,_,he⟩,_⟩ := n7_recovery013_extend M π hirr y i j r hj hr S a b hs ha hb
  refine ⟨F,hf,?_⟩
  intro u hu
  rw [← n7_recovery016_unit (m t) (m (z i)) (m (z r)) u hu]
  exact he
end Q484.PackSeven
