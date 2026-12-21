import JPackSevenLocalizeDistance
import JPackSevenChartUnit
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false

theorem n7_unit_hyperplane {B : Type} [CommRing B] (π z : B) (u : Bˣ) :
    JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z * (u : B)))) =
      JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z))) := by
  apply congrArg (JPGeoSatIdeal π)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,rfl⟩
    rw [mul_comm z]
    exact (Ideal.span (Set.range (fun _ : Unit => z))).mul_mem_left _ (Ideal.subset_span ⟨(),rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨_,rfl⟩
    have h : z * (u : B) ∈ Ideal.span (Set.range (fun _ : Unit => z * (u : B))) :=
      Ideal.subset_span ⟨(),rfl⟩
    have h' := (Ideal.span (Set.range (fun _ : Unit => z * (u : B)))).mul_mem_left (↑u⁻¹ : B) h
    rw [mul_comm (↑u⁻¹ : B)] at h'
    rw [mul_assoc,Units.mul_inv,mul_one] at h'
    exact h'

theorem n7_overlap_normalized_distance {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R] (π z t : R) (F : Localization.Away t →+* valuationSubring p L)
    (ht : ‖(F (algebraMap R (Localization.Away t) t) : L)‖ = 1) :
    let f := algebraMap R (Localization.Away t)
    ∃ w : Localization.Away t, f t * w = 1 ∧
      n7_reduction_sup F (JPGeoSatIdeal (f π) (Ideal.span (Set.range (fun _ : Unit => f z * w)))) =
        n7_reduction_sup (F.comp f) (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) := by
  intro f
  have h : IsUnit (f t) := IsLocalization.map_units (Localization.Away t)
    (⟨t,1,pow_one t⟩ : Submonoid.powers t)
  obtain ⟨u,hu⟩ := h
  refine ⟨↑u⁻¹, ?_, ?_⟩
  · rw [← hu,Units.mul_inv]
  · rw [n7_unit_hyperplane]
    exact n7_overlap_distance π z t F ht

end Q484.PackSeven

