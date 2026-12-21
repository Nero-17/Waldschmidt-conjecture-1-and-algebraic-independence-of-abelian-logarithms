import JPackSevenModelMap
open Filter Topology Q484.Main Q484.Geometry
namespace Q484.PackSeven

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem quotient_saturation_map {R : Type*} [CommRing R] (D E : Ideal R) (h : D ≤ E)
    (π g : R) (x : R ⧸ D)
    (hx : x ∈ JPGeoSatIdeal (Ideal.Quotient.mk D π)
      (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk D g)))) :
    Ideal.Quotient.factor h x ∈ JPGeoSatIdeal (Ideal.Quotient.mk E π)
      (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk E g))) := by
  have hs := saturated_principal_map (R := R ⧸ D) (S := R ⧸ E)
    (Ideal.Quotient.factor h) (Ideal.Quotient.mk D π) (Ideal.Quotient.mk D g) x hx
  have he (a : R) : Ideal.Quotient.factor h (Ideal.Quotient.mk D a) = Ideal.Quotient.mk E a := rfl
  simp only [he] at hs
  exact hs

theorem chart_model_tendsto (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I : Type} (a : ℕ → I → valuationSubring p L)
    (D E : Ideal (MvPolynomial I (valuationSubring p L))) (h : D ≤ E)
    (ha : ∀ n, ∀ x ∈ E, MvPolynomial.aeval (a n) x = 0)
    (π g : MvPolynomial I (valuationSubring p L))
    (ht : ∀ y ∈ JPGeoSatIdeal (Ideal.Quotient.mk E π)
      (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk E g))),
      Tendsto (fun n => reductionDistance p L (chartEval (a n) E (ha n) y : L)
        (chartEval (a n) E (ha n) y).property) atTop (𝓝 0)) :
    ∀ x ∈ JPGeoSatIdeal (Ideal.Quotient.mk D π)
      (Ideal.span (Set.range (fun _ : Unit => Ideal.Quotient.mk D g))),
      Tendsto (fun n => reductionDistance p L
        (chartEval (a n) D (fun t ht => ha n t (h ht)) x : L)
        (chartEval (a n) D (fun t ht => ha n t (h ht)) x).property) atTop (𝓝 0) := by
  intro x hx
  have hy := quotient_saturation_map _ _ h π g x hx
  have hlim := ht (Ideal.Quotient.factor h x) hy
  simpa only [reductionDistance_eq, chartEval_quotient_factor] using hlim

end Q484.PackSeven
