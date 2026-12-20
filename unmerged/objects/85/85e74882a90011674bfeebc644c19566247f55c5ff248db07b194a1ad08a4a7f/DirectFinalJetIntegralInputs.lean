import Q484.Division.IntegralNorm
import Q484.SignedFull.DirectFinalJetScalarBound

namespace Q484.Signed.Direct
open scoped NumberField
open Q484.Crystal
variable {F K : Type*} [Field F] [NormedField K]

theorem finalJetIntegral_norm [NumberField F] [IsUltrametricDist K]
    (φ : F →+* K) (x : 𝓞 F) : ‖φ (x : F)‖ ≤ 1 :=
  Q484.Division.integral_norm_le_one φ x

theorem finalJetRoot_norm (φ : F →+* K) (ρ : F) {n : ℕ} (hn : n ≠ 0)
    (hρ : ρ^n = 1) : ‖φ ρ‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp
  rw [← norm_pow, ← map_pow, hρ, map_one, norm_one, one_pow]

theorem finalScalarPolynomial_integral_norm {F K V I J : Type} [Field F] [NumberField F]
    [NormedField K] [IsUltrametricDist K] {n : ℕ} (φ : F →+* K) (z : V → K)
    (e : Fin n ≃ Col I J) (x : 𝓞 F) (r : ℕ) (d : Fin n →₀ ℕ) :
    ‖MvPolynomial.eval₂Hom φ z (finalScalarPolynomial V e (x : F) r d)‖ ≤ 1 := by
  simpa only [max_eq_left (finalJetIntegral_norm φ x), one_pow] using
    finalScalarPolynomial_bound φ z e (x : F) r d

#print axioms finalJetIntegral_norm
#print axioms finalJetRoot_norm
#print axioms finalScalarPolynomial_integral_norm
end Q484.Signed.Direct
