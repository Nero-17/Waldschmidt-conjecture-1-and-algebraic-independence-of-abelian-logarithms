import Q484.Mixed.RationalNorm
import Q484.SignedFull.DirectFinalJetScalarBound

namespace Q484.Signed.Direct
open scoped NumberField
open Q484.Crystal
variable {F K : Type} [Field F] [NormedField K] [CharZero K] [IsUltrametricDist K]
    {p N : ℕ}

theorem finalJetFraction_norm (φ : F →+* K) (hp : p.Prime)
    (hnorm : ‖(p : K)‖ = (p : ℝ)⁻¹) (hN : ¬ p ∣ N) (a : ℕ) :
    ‖φ ((a : F) / N)‖ ≤ 1 := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p : K)⁻¹, by rw [norm_inv,hnorm,inv_inv]; exact h⟩ }
  have hs : ‖(p : K)‖ < 1 := by rw [hnorm]; exact inv_lt_one_of_one_lt₀ h
  rw [map_div₀,map_natCast,map_natCast,norm_div,
    Q484.Mixed.coprime_natCast_norm hs (hp.coprime_iff_not_dvd.mpr hN),div_one]
  exact IsUltrametricDist.norm_natCast_le_one K a

theorem finalJetFraction_clear [NumberField F] (hN : N ≠ 0) (a : ℕ) :
    (N : F) * ((a : F) / N) = ((a : 𝓞 F) : F) := by
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
  simp

theorem finalScalarPolynomial_fraction {V I J : Type} {n : ℕ}
    (φ : F →+* K) (hp : p.Prime) (hnorm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hN : ¬ p ∣ N) (a : ℕ) (z : V → K) (e : Fin n ≃ Col I J) (r : ℕ) (d : Fin n →₀ ℕ) :
    ‖MvPolynomial.eval₂Hom φ z (finalScalarPolynomial V e ((a : F) / N) r d)‖ ≤ 1 := by
  simpa only [max_eq_left (finalJetFraction_norm φ hp hnorm hN a),one_pow] using
    finalScalarPolynomial_bound φ z e ((a : F) / N) r d

#print axioms finalScalarPolynomial_fraction
#print axioms finalJetFraction_clear
end Q484.Signed.Direct
