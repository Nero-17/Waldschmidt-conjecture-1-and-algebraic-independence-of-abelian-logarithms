import JPackSevenScalarInjective
import Mathlib.RingTheory.Flat.TorsionFree
open Q484.Main
namespace Q484.PackSeven

theorem saturated_quotient_flat {A R : Type*} [CommRing A]
    [IsDedekindDomain A] [CommRing R] [Algebra A R] (π : A) (I : Ideal R)
    (hfac : ∀ b : A, b ≠ 0 → ∃ u : Aˣ, ∃ n : ℕ, b = (u : A) * π ^ n) :
    Module.Flat A (R ⧸ JPGeoSatIdeal (algebraMap A R π) I) := by
  letI : Module.IsTorsionFree A (R ⧸ JPGeoSatIdeal (algebraMap A R π) I) := by
    constructor
    intro a ha
    have ha0 : a ≠ 0 := by
      first
      | exact nonZeroDivisors.ne_zero ha
      | exact ha
      | exact ha.ne_zero
    intro x y hxy
    apply saturated_scalar_injective (algebraMap A R) π I hfac a ha0
    have he : Ideal.Quotient.mk (JPGeoSatIdeal (algebraMap A R π) I) (algebraMap A R a) =
        algebraMap A (R ⧸ JPGeoSatIdeal (algebraMap A R π) I) a :=
      (Ideal.Quotient.mkₐ A (JPGeoSatIdeal (algebraMap A R π) I)).commutes a
    rw [he]
    simpa only [Algebra.smul_def] using hxy
  infer_instance

end Q484.PackSeven
