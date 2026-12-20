import Q484.HeightFull.ChosenPsiChartDouble
import Q484.HeightFull.ChosenManyPsiSeries
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial NumberField
noncomputable section
variable {I J F : Type} [Field F] [NumberField F] {K : PsiAxis I → Type}
set_option maxHeartbeats 1200000

theorem psiManyChartSeries_double_scaled (g₂ : I → F) (n₀ : ℕ) (row col : J → I) (u : I → PowerSeries F)
    (e : Sigma K ≃ J) {b d : ℕ} (hg : ∀ i, IsIntegral ℤ ((b:F)*(g₂ i/2))) (hd : 2 ≤ d)
    (hu : ∀ i, psiDoubleClear (integralClosure ℤ F).toSubring b d (u i)) (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 1)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    (a : 𝓞 F) (ha : a ∈ D) :
    psiDoubleClear (psiChartRing I J F) b d
      (PowerSeries.C (C (C (a:F))) * psiManyChartSeries g₂ n₀ row col u e p) := by
  have hw (i : I) := directPsiShift_clear (I:=I) (J:=J) b (g₂ i) (hg i) n₀ i
  have ht (j : J) (s : Bool) :
      psiDoubleClear (psiChartRing I J F) b d (psiCorrection (g₂ (row j)) n₀ row col (u (row j)) j s) := by
    refine psiDoubleClear.mul (psiScalarUnit_double J (col j) _ ?_)
      ((psiTorusExp_clear (g₂ (row j)) n₀ _ col j s (hw (row j)) (psiHKernel_clear b (g₂ (row j)) (hg (row j)))).double.inc hd)
    split
    · exact hu (row j)
    · exact (hu (row j)).inv_of_one (h0 (row j))
  refine psiDoubleClear.eval_scaled (C.comp C) _ (psiChartPoly e p) (a:F) ?_
    (psiSubstitution_double row col _ _ (fun i r => (hw i r).inc (by omega)) ht)
  intro m
  refine psiCoeffRing_C (psiCoeffRing_C ?_)
  obtain ⟨c,hc⟩ := psiChartPoly_clear e hp m a ha
  change (a:F) * _ ∈ (integralClosure ℤ F).toSubring
  exact hc ▸ c.property
theorem psiManyChartSeries_double (g₂ : I → F) (n₀ : ℕ) (row col : J → I) (u : I → PowerSeries F)
    (e : Sigma K ≃ J) {b d : ℕ} (hg : ∀ i, IsIntegral ℤ ((b:F)*(g₂ i/2))) (hd : 2 ≤ d)
    (hu : ∀ i, psiDoubleClear (integralClosure ℤ F).toSubring b d (u i)) (h0 : ∀ i, PowerSeries.constantCoeff (u i) = 1)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    {h cut : ℕ} (hh : h ≤ cut) (t : MarkParam I J →₀ ℕ) :
    gridIdealClear (D * Ideal.span {((b^cut * (2*cut).factorial^d : ℕ) : 𝓞 F)})
      (chosenTotalCoeff (psiManyChartSeries g₂ n₀ row col u e p) h t) :=
  psiResult_double b d cut _ (psiManyChartSeries_double_scaled g₂ n₀ row col u e hg hd hu h0 hp) hh t

#print axioms psiManyChartSeries_double
end
end Q484.Signed.Direct

