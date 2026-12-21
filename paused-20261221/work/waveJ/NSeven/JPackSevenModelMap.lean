import JPackSevenIntegralIdeal
open Q484.Main
namespace Q484.PackSeven
noncomputable section

theorem saturated_principal_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (π g x : R)
    (hx : x ∈ JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => g)))) :
    f x ∈ JPGeoSatIdeal (f π) (Ideal.span (Set.range (fun _ : Unit => f g))) := by
  obtain ⟨n,hn⟩ := hx
  have h : Ideal.span (Set.range (fun _ : Unit => g)) ≤
      Ideal.comap f (Ideal.span (Set.range (fun _ : Unit => f g))) := by
    apply Ideal.span_le.mpr
    rintro y ⟨a,rfl⟩
    exact Ideal.subset_span (show f g ∈ Set.range (fun _ : Unit => f g) from ⟨a,rfl⟩)
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_mul]
  exact h hn

variable {O I : Type} [CommRing O]

theorem chart_equations_le {S : Set (I → O)} (D : Ideal (MvPolynomial I O))
    (h : ∀ a ∈ S, ∀ x ∈ D, MvPolynomial.aeval a x = 0) :
    D ≤ integralChartIdeal S := by
  intro x hx
  exact (integralChartIdeal_mem S x).mpr fun a ha => h a ha x hx

theorem chartEval_quotient_factor (a : I → O) (D E : Ideal (MvPolynomial I O))
    (h : D ≤ E) (ha : ∀ x ∈ E, MvPolynomial.aeval a x = 0)
    (x : MvPolynomial I O ⧸ D) :
    chartEval a E ha (Ideal.Quotient.factor h x) =
      chartEval a D (fun t ht => ha t (h ht)) x := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

end
end Q484.PackSeven
