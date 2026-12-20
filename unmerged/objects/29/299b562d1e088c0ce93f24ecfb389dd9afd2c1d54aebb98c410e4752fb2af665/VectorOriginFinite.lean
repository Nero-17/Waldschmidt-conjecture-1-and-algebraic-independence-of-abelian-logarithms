import Mathlib

namespace Q484.HeightFull

theorem vectorOriginFinite {K F R₀ W : Type*} [Field K] [Field F] [Algebra K F]
    [CommRing R₀] [CommRing W] [Algebra R₀ W]
    (R : Subalgebra K F) (u : R₀) [IsLocalization.Away u W]
    (j : W →+* F) (s : F) (hs : j (algebraMap R₀ W u) = s)
    (mem : ∀ a, j (algebraMap R₀ W a) ∈ R) (f : W) :
    ∃ n : ℕ, s^n * j f ∈ R := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj u f
  refine ⟨n,?_⟩
  rw [← hs,← map_pow,mul_comm,← map_mul,ha]
  exact mem a

#print axioms vectorOriginFinite
end Q484.HeightFull
