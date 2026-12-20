import Q484.Quant.WordPlaces
namespace Q484.JointCrystal
open NumberField IsDedekindDomain Q484.Quant

theorem manyNodePlaces {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsScalarTower ℚ K F] [FiniteDimensional K F]
    (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {m a k N e : ℕ} (hK : Module.finrank ℚ K ≤ m ^ a) (hN : N ≤ m ^ k)
    (hd : Module.finrank K F ≤ N ^ e) :
    (primesOverFinset place (𝓞 F)).card ≤ m ^ (a + k * e) := by
  refine (word_places p place F).trans ?_
  rw [← Module.finrank_mul_finrank ℚ K F,pow_add,pow_mul]
  exact Nat.mul_le_mul hK (hd.trans (Nat.pow_le_pow_left hN _))

end Q484.JointCrystal
