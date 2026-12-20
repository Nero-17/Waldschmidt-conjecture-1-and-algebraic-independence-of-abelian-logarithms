import Q484.SignedFull.DirectPsiMassRadius

namespace Q484.Signed.Direct
open Q484.Smooth MvPolynomial
variable {V A F : Type} [Field F] (φ : F →+* ℂ)
    (P : PowerSeries (MvPolynomial V (MvPolynomial A F))) {C B : ℝ} {h H : ℕ}

theorem psiRadiusMass_layer (hc : 0 < C) (hp : psiRadiusMass φ P C⁻¹ H ≤ B)
    (hh : h ≤ H) : psiLayerMass φ P h ≤ B*C^h := by
  have ht : psiLayerMass φ P h * (C⁻¹)^h ≤ B :=
    (Finset.single_le_sum (f := fun i => psiLayerMass φ P i * (C⁻¹)^i)
      (fun i _ => mul_nonneg (psiLayerMass_nonneg φ P i) (by positivity))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))).trans hp
  rw [inv_pow, ← div_eq_mul_inv] at ht
  exact (div_le_iff₀ (pow_pos hc h)).mp ht

theorem psiRadiusMass_coeff (hc : 0 < C) (hp : psiRadiusMass φ P C⁻¹ H ≤ B)
    (hh : h ≤ H) (t : V →₀ ℕ) :
    simplexMass (MvPolynomial.map φ ((PowerSeries.coeff h P).coeff t)) ≤ B*C^h := by
  refine le_trans ?_ (psiRadiusMass_layer φ P hc hp hh)
  simpa only [Finset.sum_singleton,psiLayerMass] using psiPolyMass_partial φ (PowerSeries.coeff h P) {t}

theorem psiRadiusMass_coeff_norm (hc : 0 < C) (hp : psiRadiusMass φ P C⁻¹ H ≤ B)
    (hh : h ≤ H) (t : V →₀ ℕ) (m : A →₀ ℕ) :
    ‖φ (((PowerSeries.coeff h P).coeff t).coeff m)‖ ≤ B*C^h := by
  refine le_trans ?_ (psiRadiusMass_coeff φ P hc hp hh t)
  simpa only [Finset.sum_singleton,coeff_map] using
    simplexMass_partial (MvPolynomial.map φ ((PowerSeries.coeff h P).coeff t)) {m}

#print axioms psiRadiusMass_coeff
#print axioms psiRadiusMass_coeff_norm
end Q484.Signed.Direct

