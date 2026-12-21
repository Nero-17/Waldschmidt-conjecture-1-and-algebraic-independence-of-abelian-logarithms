import Q484.Corpet25.Model
namespace Q484.Main
variable {R : Type*} [CommRing R]
def JPGeoSatIdeal (π : R) (I : Ideal R) : Ideal R where
  carrier := {g | ∃ n : ℕ, π ^ n * g ∈ I}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [mul_add, pow_add]
    apply I.add_mem
    · rw [mul_comm (π ^ m), mul_assoc]
      exact I.mul_mem_left _ hm
    · rw [mul_assoc]
      exact I.mul_mem_left _ hn
  smul_mem' := by
    rintro a x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact I.mul_mem_left _ hn

theorem JPGeoSatIdeal_mul_iff (π : R) (I : Ideal R) (g : R) :
    π * g ∈ JPGeoSatIdeal π I ↔ g ∈ JPGeoSatIdeal π I := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [pow_succ, mul_assoc]⟩
  · exact fun hg => (JPGeoSatIdeal π I).mul_mem_left π hg
end Q484.Main
