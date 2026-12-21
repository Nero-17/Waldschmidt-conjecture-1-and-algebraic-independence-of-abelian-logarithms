import JATowerPrimeRows

namespace Q484.Local
open NumberField IsDedekindDomain
open scoped NumberField

theorem towerValuationOfLiesOver {F : Type} [Field F] [NumberField F]
    (prime : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    [prime.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    prime.valuation F (p : F) < 1 := by
  have hm : (p : ℤ) ∈ Ideal.span {(p : ℤ)} :=
    Ideal.subset_span (Set.mem_singleton _)
  have hv := (Ideal.mem_of_liesOver prime.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp hm
  have hp : (p : 𝓞 F) ∈ prime.asIdeal := by simpa using hv
  rw [← map_natCast (algebraMap (𝓞 F) F) p]
  exact (prime.valuation_lt_one_iff_mem (K := F) (p : 𝓞 F)).mpr hp

theorem towerPrimeNormOfLiesOver {F K : Type} [Field F] [NumberField F]
    [NormedField K] [Algebra F K] (prime : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    [prime.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (compat : ∀ x : F, ‖algebraMap F K x‖ ≤ 1 → prime.valuation F x ≤ 1) :
    ‖(p : K)‖ < 1 :=
  towerPrimeNormOfCompat prime compat (towerValuationOfLiesOver prime p)

end Q484.Local
