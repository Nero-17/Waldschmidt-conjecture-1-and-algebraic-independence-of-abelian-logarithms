import JPGeoSatIdeal
namespace Q484.Main
variable {R : Type*} [CommRing R]
theorem JPGeoSatIdeal_quotient_mul_injective (π : R) (I : Ideal R) :
    Function.Injective
      (fun x : R ⧸ JPGeoSatIdeal π I =>
        Ideal.Quotient.mk (JPGeoSatIdeal π I) π * x) := by
  intro x y h
  apply sub_eq_zero.mp
  have hz : Ideal.Quotient.mk (JPGeoSatIdeal π I) π * (x - y) = 0 := by
    rw [mul_sub, h, sub_self]
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (x - y)
  rw [← hg] at hz ⊢
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hz
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((JPGeoSatIdeal_mul_iff π I g).mp hz)

theorem JPGeoSatIdeal_eq_comap_map (π : R) (I : Ideal R) :
    JPGeoSatIdeal π I = Ideal.comap (algebraMap R (Localization.Away π))
      (Ideal.map (algebraMap R (Localization.Away π)) I) := by
  ext g
  rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff (Submonoid.powers π)]
  change (∃ n : ℕ, π ^ n * g ∈ I) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨π ^ n, n, rfl⟩, hn⟩
  · rintro ⟨⟨a, ha⟩, hg⟩
    obtain ⟨n, rfl⟩ := ha
    exact ⟨n, hg⟩
end Q484.Main
