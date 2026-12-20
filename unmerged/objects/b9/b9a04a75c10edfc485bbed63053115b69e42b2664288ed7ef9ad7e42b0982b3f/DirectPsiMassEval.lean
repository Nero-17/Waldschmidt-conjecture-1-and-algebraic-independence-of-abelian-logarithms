import Q484.SignedFull.DirectPsiMassRadius
namespace Q484.Signed.Direct
open Q484.Smooth MvPolynomial
variable {F V A I : Type} [Field F]
theorem psiRadiusMass_eval (φ : F →+* ℂ) (r : ℝ) (H : ℕ) (hr : 0 ≤ r)
    (z : I → PowerSeries (MvPolynomial V (MvPolynomial A F)))
    (hz : ∀ i, psiRadiusMass φ (z i) r H ≤ 2) (p : MvPolynomial I F) :
    psiRadiusMass φ (eval₂Hom ((PowerSeries.C.comp C).comp C) z p) r H ≤
      simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree := by
  classical
  have hs : simplexMass (MvPolynomial.map φ p) = ∑ d ∈ p.support, ‖φ (p.coeff d)‖ := by
    unfold simplexMass
    rw [MvPolynomial.support_map_of_injective _ φ.injective]
    simp only [coeff_map]
  rw [hs,Finset.sum_mul]
  conv_lhs => rw [p.as_sum,map_sum]
  refine (psiRadiusMass_sum φ _ _ hr H).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [eval₂Hom_monomial]
  refine (psiRadiusMass_mul φ _ _ hr H).trans ?_
  refine mul_le_mul ?_ ?_ (psiRadiusMass_nonneg φ _ hr H) (norm_nonneg _)
  · simp only [RingHom.comp_apply,psiRadiusMass_C]
    refine (psiPolyMass_monomial φ 0 (C (p.coeff d))).trans ?_
    rw [map_C]
    exact simplexMass_C _
  · unfold Finsupp.prod
    refine (psiRadiusMass_prod φ _ _ hr H).trans ?_
    calc
      _ ≤ ∏ i ∈ d.support, (2:ℝ)^(d i) := Finset.prod_le_prod₀
        (fun i _ => psiRadiusMass_nonneg φ _ hr H)
        (fun i _ => (psiRadiusMass_pow φ (z i) hr H (d i)).trans
          (pow_le_pow_left₀ (psiRadiusMass_nonneg φ _ hr H) (hz i) _))
      _ ≤ _ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact pow_le_pow_right₀ (by norm_num) (le_totalDegree hd)
#print axioms psiRadiusMass_eval
end Q484.Signed.Direct

