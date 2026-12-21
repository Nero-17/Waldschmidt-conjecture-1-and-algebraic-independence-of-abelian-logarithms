import JQGeoSatClosure
open Q484.Main
namespace Q484.PackSeven

theorem saturated_scalar_injective {A R : Type*} [CommRing A] [CommRing R]
    (f : A →+* R) (π : A) (I : Ideal R)
    (hfac : ∀ b : A, b ≠ 0 → ∃ u : Aˣ, ∃ n : ℕ, b = (u : A) * π ^ n)
    (a : A) (ha : a ≠ 0) :
    Function.Injective (fun x : R ⧸ JPGeoSatIdeal (f π) I =>
      Ideal.Quotient.mk (JPGeoSatIdeal (f π) I) (f a) * x) := by
  let g : A →+* (R ⧸ JPGeoSatIdeal (f π) I) :=
    (Ideal.Quotient.mk (JPGeoSatIdeal (f π) I)).comp f
  have hπ : Function.Injective (fun x : R ⧸ JPGeoSatIdeal (f π) I => g π * x) :=
    JPGeoSatIdeal_quotient_mul_injective (f π) I
  have hpow : ∀ n : ℕ, Function.Injective
      (fun x : R ⧸ JPGeoSatIdeal (f π) I => g π ^ n * x) := by
    intro n
    induction n with
    | zero => intro x y h; simpa using h
    | succ n ih =>
      intro x y h
      apply ih
      apply hπ
      change g π ^ (n + 1) * x = g π ^ (n + 1) * y at h
      rw [pow_succ', mul_assoc, mul_assoc] at h
      exact h
  obtain ⟨u,n,hu⟩ := hfac a ha
  intro x y h
  change g a * x = g a * y at h
  rw [hu, map_mul, map_pow, mul_assoc, mul_assoc] at h
  apply hpow n
  have h' := congrArg (fun z => g (↑(u⁻¹) : A) * z) h
  have hu' : g (↑(u⁻¹) : A) * g (u : A) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  simpa only [← mul_assoc, hu', one_mul] using h'

end Q484.PackSeven
