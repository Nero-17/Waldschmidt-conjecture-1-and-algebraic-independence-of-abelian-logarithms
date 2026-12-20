import Q484.SignedFull.DirectPsiMassEval
import Q484.SignedFull.DirectPsiChartBound
import Q484.SignedFull.DirectPsiChartSeries
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
variable {F I J : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
theorem psiChartSeries_radius (φ : F →+* ℂ) (g₂ : F) (n₀ : ℕ) (row col : J → I)
    (u : PowerSeries F) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
    (H : ℕ) {B : ℝ} (hb : 0 < B)
    (h : ∀ i k, k ≤ H →
      psiLayerMass φ (psiSubstitution row col (directPsiShift n₀ g₂)
        (psiCorrection g₂ n₀ row col u) i) k ≤ B^k) :
    psiRadiusMass φ (psiChartSeries g₂ n₀ row col u e p) (2*B)⁻¹ H ≤
      simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree := by
  refine (psiRadiusMass_eval φ _ H (by positivity : 0 ≤ (2*B)⁻¹)
    (psiSubstitution row col (directPsiShift n₀ g₂) (psiCorrection g₂ n₀ row col u))
    (fun i => psiRadiusMass_le_two φ _ (by positivity) H (h i) ?_) (psiChartPoly e p)).trans ?_
  · exact mul_le_mul (psiChartPoly_mass e φ p)
      (pow_le_pow_right₀ (by norm_num) (psiChartPoly_degree e p)) (by positivity)
        (simplexMass_nonneg _)
  · apply le_of_eq
    field_simp
#print axioms psiChartSeries_radius
end Q484.Signed.Direct

