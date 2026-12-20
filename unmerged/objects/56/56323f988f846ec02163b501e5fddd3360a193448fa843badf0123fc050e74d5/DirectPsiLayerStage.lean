import Q484.SignedFull.DirectPsiChartUniform
import Q484.SignedFull.DirectPsiChartDegree
import Q484.HeightFull.ChosenStageMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
open Q484.HeightDisk Q484.Criterion Q484.Scales Filter
set_option maxHeartbeats 1400000 in
theorem psiChart_layer_stage (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E W)) (n₀ : ℕ)
    {I J : Type} (a : ℕ) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∀ᶠ m : ℕ in atTop, ∀ {F : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
      (σ : F →+* ℂ) (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (cut : ℕ) {P₀ : ℝ},
      (m:ℝ) ≤ P₀ → P₀ * (smoothR m)^a ≤ (m:ℝ)^2 →
      (cut:ℝ) ≤ P₀*(smoothR m)^a → (p.totalDegree:ℝ) ≤ P₀*(smoothR m)^a →
      simplexMass (MvPolynomial.map σ p) ≤ Real.exp (P₀*(smoothR m)^a) →
      let S := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e p
      ∀ h ≤ cut, ∀ t, (chosenTotalCoeff S h t).totalDegree ≤ 2*cut+p.totalDegree ∧
        ∀ j, ‖σ ((chosenTotalCoeff S h t).coeff j)‖ ≤ Real.exp (P₀*(smoothR m)^(a+4)) := by
  intro u
  obtain ⟨C₀,hC,hq⟩ := psiChartSeries_uniform E W T hw hflow n₀
  filter_upwards [Q484.Height.chosenStageMass 1 0 a, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C₀)] with m budget hm
  intro F _ _ K σ row col e p cut P₀ hp hsize hc hd hmass S h hh t
  have hm1 : 1 ≤ (m:ℝ) := hC.trans hm
  refine ⟨(psiChartSeries_degree _ _ _ _ _ _ _ h t).trans (by omega),?_⟩
  intro j
  have hu := simplexMass_partial (MvPolynomial.map σ (chosenTotalCoeff S h t)) {j}
  rw [Finset.sum_singleton,coeff_map] at hu
  have hz := budget (cut:=h) (B:=1) hp hsize ((Nat.cast_le.mpr hh).trans hc) hd
    (simplexMass_nonneg _) hmass zero_le_one (by simpa using hm1)
    (zero_le_one.trans hC) (by simpa using hm)
  refine hu.trans ((hq σ row col e p h t).trans ?_)
  simpa only [pow_zero,one_mul,one_pow,mul_one] using hz
#print axioms psiChart_layer_stage
end Q484.Signed.Direct
