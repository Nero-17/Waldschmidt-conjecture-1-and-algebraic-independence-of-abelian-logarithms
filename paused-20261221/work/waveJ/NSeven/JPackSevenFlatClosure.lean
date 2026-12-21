import JPackSevenFlat
open Q484.Main
namespace Q484.PackSeven

theorem flat_hyperplane_closure {A R : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing R] [Algebra A R] (π : A) (g : R)
    (hfac : ∀ b : A, b ≠ 0 → ∃ u : Aˣ, ∃ n : ℕ, b = (u : A) * π ^ n) :
    let f := algebraMap R (Localization.Away (algebraMap A R π))
    let I := Ideal.span (Set.range (fun _ : Unit => g))
    Module.Flat A (R ⧸ Ideal.comap f (Ideal.map f I)) := by
  intro f I
  have he : Ideal.comap f (Ideal.map f I) = JPGeoSatIdeal (algebraMap A R π) I :=
    (JPGeoSatIdeal_eq_comap_map (algebraMap A R π) I).symm
  rw [he]
  exact saturated_quotient_flat π I hfac

end Q484.PackSeven
