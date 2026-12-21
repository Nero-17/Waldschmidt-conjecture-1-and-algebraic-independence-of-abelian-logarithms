import JPackSevenFlatClosure
open Q484.Main
namespace Q484.PackSeven
set_option maxHeartbeats 1200000

theorem n7_generic_fiber {R : Type*} [CommRing R] (π : R) (I : Ideal R) :
    let f := algebraMap R (Localization.Away π)
    Ideal.map f (JPGeoSatIdeal π I) = Ideal.map f I := by
  intro f
  rw [JPGeoSatIdeal_eq_comap_map]
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr le_rfl
  · exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mp le_rfl)

theorem n7_closure_unique {R : Type*} [CommRing R] (π : R) (I J : Ideal R)
    (hJ : JPGeoSatIdeal π J = J)
    (hgen : Ideal.map (algebraMap R (Localization.Away π)) J =
      Ideal.map (algebraMap R (Localization.Away π)) I) :
    J = JPGeoSatIdeal π I := by
  calc
    J = JPGeoSatIdeal π J := hJ.symm
    _ = JPGeoSatIdeal π I := by rw [JPGeoSatIdeal_eq_comap_map,JPGeoSatIdeal_eq_comap_map,hgen]

theorem n7_hyperplane_model {O R : Type*} [CommRing O] [IsDedekindDomain O]
    [CommRing R] [Algebra O R] (π : O) (g : R)
    (hfac : ∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n) :
    let t := algebraMap O R π
    let I := Ideal.span (Set.range (fun _ : Unit => g))
    let J := JPGeoSatIdeal t I
    let f := algebraMap R (Localization.Away t)
    Module.Flat O (R ⧸ J) ∧ Ideal.map f J = Ideal.map f I ∧ JPGeoSatIdeal t J = J := by
  intro t I J f
  have he : Ideal.map f J = Ideal.map f I := n7_generic_fiber t I
  refine ⟨saturated_quotient_flat π I hfac,he,?_⟩
  rw [JPGeoSatIdeal_eq_comap_map,he]
  exact (JPGeoSatIdeal_eq_comap_map t I).symm

end Q484.PackSeven
