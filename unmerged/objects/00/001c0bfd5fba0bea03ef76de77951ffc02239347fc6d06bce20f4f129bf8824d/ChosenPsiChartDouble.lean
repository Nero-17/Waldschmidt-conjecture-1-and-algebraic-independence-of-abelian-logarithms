import Q484.HeightFull.ChosenPsiResultDouble
import Q484.HeightFull.ChosenPsiDoubleEval
import Q484.HeightFull.ChosenPsiChartClear
import Q484.HeightFull.ChosenPsiShiftClear
import Q484.HeightFull.ChosenPsiScalarDouble
import Q484.SignedFull.DirectPsiChartBound
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial NumberField
noncomputable section
variable {I J F : Type} [Field F] [NumberField F] {K : PsiAxis I → Type}
set_option maxHeartbeats 1200000

theorem psiDoubleClear.inc {R : Type} [CommRing R] {S : Subring R} {b d e : ℕ}
    {x : PowerSeries R} (h : psiDoubleClear S b d x) (hle : d ≤ e) : psiDoubleClear S b e x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  intro n
  rw [pow_add]
  convert S.mul_mem (S.pow_mem (psiDoubleClear.nat_mem S (2*n).factorial) k) (h n) using 1
  ring

theorem psiChartSeries_double_scaled (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    (e : Sigma K ≃ J) {b d : ℕ} (hb : IsIntegral ℤ ((b:F)*(g₂/2))) (hd : 2 ≤ d)
    (hu : psiDoubleClear (integralClosure ℤ F).toSubring b d u) (h0 : PowerSeries.constantCoeff u = 1)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    (a : 𝓞 F) (ha : a ∈ D) :
    psiDoubleClear (psiChartRing I J F) b d
      (PowerSeries.C (C (C (a:F))) * psiChartSeries g₂ n₀ row col u e p) := by
  have hw := directPsiShift_clear (I:=I) (J:=J) b g₂ hb n₀
  have ht (j : J) (s : Bool) :
      psiDoubleClear (psiChartRing I J F) b d (psiCorrection g₂ n₀ row col u j s) := by
    refine psiDoubleClear.mul (psiScalarUnit_double J (col j) _ ?_)
      ((psiTorusExp_clear g₂ n₀ _ col j s (hw (row j)) (psiHKernel_clear b g₂ hb)).double.inc hd)
    split
    · exact hu
    · exact hu.inv_of_one h0
  refine psiDoubleClear.eval_scaled (C.comp C) _ (psiChartPoly e p) (a:F) ?_
    (psiSubstitution_double row col _ _ (fun i r => (hw i r).inc (by omega)) ht)
  intro m
  refine psiCoeffRing_C (psiCoeffRing_C ?_)
  obtain ⟨c,hc⟩ := psiChartPoly_clear e hp m a ha
  change (a:F) * _ ∈ (integralClosure ℤ F).toSubring
  exact hc ▸ c.property
theorem psiChartSeries_double (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    (e : Sigma K ≃ J) {b d : ℕ} (hb : IsIntegral ℤ ((b:F)*(g₂/2))) (hd : 2 ≤ d)
    (hu : psiDoubleClear (integralClosure ℤ F).toSubring b d u) (h0 : PowerSeries.constantCoeff u = 1)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    {h cut : ℕ} (hh : h ≤ cut) (t : MarkParam I J →₀ ℕ) :
    gridIdealClear (D * Ideal.span {((b^cut * (2*cut).factorial^d : ℕ) : 𝓞 F)})
      (chosenTotalCoeff (psiChartSeries g₂ n₀ row col u e p) h t) :=
  psiResult_double b d cut _ (psiChartSeries_double_scaled g₂ n₀ row col u e hb hd hu h0 hp) hh t

#print axioms psiChartSeries_double
end
end Q484.Signed.Direct
