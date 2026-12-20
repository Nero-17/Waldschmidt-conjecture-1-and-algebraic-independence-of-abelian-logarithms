import Q484.HeightFull.ChosenPsiChartUniform
import Q484.HeightDisk.LongWExists
import Q484.HeightDisk.FormalFlowExists
namespace Q484.Signed.Direct
open Q484.HeightDisk Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth
open PowerSeries NumberField
set_option maxHeartbeats 1800000

theorem psiChartSeries_integral_model (E : WeierstrassCurve ℚ)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂) (h3 : IsIntegral ℤ E.a₃)
    (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆) :
    ∃ W T : PowerSeries ℚ, LongWEquation E W ∧
      derivative (X*T) = subst (X*T) (longField E W) ∧ ∀ n₀ : ℕ,
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {F I J : Type} [Field F] [NumberField F] {K : PsiAxis I → Type}
      (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (D : Ideal (𝓞 F)), D ≠ ⊥ → gridIdealClear D p → ∀ cut : ℕ,
      let den := D * Ideal.span {((24^cut * (2*cut).factorial^3 : ℕ) : 𝓞 F)}
      let z := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e p
      den ≠ ⊥ ∧ normalizedLogNorm den = normalizedLogNorm D +
        ((cut:ℝ) * Real.log 24 + 3 * Real.log ((2*cut).factorial:ℝ)) ∧
      ∀ h ≤ cut, ∀ t : MarkParam I J →₀ ℕ,
        let q := chosenTotalCoeff z h t
        gridIdealClear den q ∧ q.totalDegree ≤ 2*h+p.totalDegree ∧
        ∀ φ : F →+* ℂ, simplexMass (MvPolynomial.map φ q) ≤
          simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree * C₀^h := by
  obtain ⟨W,hw,_⟩ := longW_existsUnique E
  obtain ⟨T,hflow⟩ := formalFlowExists (longField E W)
  exact ⟨W,T,hw,hflow,psiChartSeries_priced E W T h1 h2 h3 h4 h6 hw hflow⟩

#print axioms psiChartSeries_integral_model
end Q484.Signed.Direct
