import Q484.HeightFull.ChosenPsiResultClear
import Q484.HeightFull.ChosenPsiTorusClear
import Q484.HeightFull.ChosenPsiShiftClear
import Q484.HeightFull.ChosenPsiScalarClear
import Q484.SignedFull.DirectPsiChartBound
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial NumberField
noncomputable section
variable {I J F : Type} [Field F] [NumberField F] {K : PsiAxis I → Type}
set_option maxHeartbeats 1200000

theorem psiJetClear.inc {R : Type} [CommRing R] {S : Subring R} {b d e : ℕ}
    {x : PowerSeries R} (h : psiJetClear S b d x) (hle : d ≤ e) : psiJetClear S b e x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  intro n
  rw [pow_add]
  convert S.mul_mem (S.pow_mem (psiJetClear.nat_mem S n.factorial) k) (h n) using 1
  ring

theorem psiChartSeries_scaled (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    (e : Sigma K ≃ J) {b d : ℕ} (hb : IsIntegral ℤ ((b:F)*(g₂/2))) (hd : 2 ≤ d)
    (hu : psiJetClear (integralClosure ℤ F).toSubring b d u) (h0 : PowerSeries.constantCoeff u = 1)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    (a : 𝓞 F) (ha : a ∈ D) :
    psiJetClear (psiChartRing I J F) b d
      (PowerSeries.C (C (C (a:F))) * psiChartSeries g₂ n₀ row col u e p) := by
  have hw := directPsiShift_clear (I:=I) (J:=J) b g₂ hb n₀
  have ht (j : J) (s : Bool) :
      psiJetClear (psiChartRing I J F) b d (psiCorrection g₂ n₀ row col u j s) := by
    refine psiJetClear.mul (psiScalarUnit_clear J (col j) _ ?_)
      ((psiTorusExp_clear g₂ n₀ _ col j s (hw (row j)) (psiHKernel_clear b g₂ hb)).inc hd)
    split
    · exact hu
    · exact hu.inv_of_one h0
  refine psiJetClear.eval_scaled (C.comp C) _ (psiChartPoly e p) (a:F) ?_
    (psiSubstitution_clear row col _ _ (fun i r => (hw i r).inc (by omega)) ht)
  intro m
  refine psiCoeffRing_C (psiCoeffRing_C ?_)
  obtain ⟨c,hc⟩ := psiChartPoly_clear e hp m a ha
  change (a:F) * _ ∈ (integralClosure ℤ F).toSubring
  exact hc ▸ c.property
theorem psiChartSeries_clear (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    (e : Sigma K ≃ J) {b d : ℕ} (hb : IsIntegral ℤ ((b:F)*(g₂/2))) (hd : 2 ≤ d)
    (hu : psiJetClear (integralClosure ℤ F).toSubring b d u) (h0 : PowerSeries.constantCoeff u = 1)
    {D : Ideal (𝓞 F)} {p : MvPolynomial (Unit × P K) F} (hp : gridIdealClear D p)
    {h cut : ℕ} (hh : h ≤ cut) (t : MarkParam I J →₀ ℕ) :
    gridIdealClear (D * Ideal.span {((b^cut * cut.factorial^d : ℕ) : 𝓞 F)})
      (chosenTotalCoeff (psiChartSeries g₂ n₀ row col u e p) h t) :=
  psiResult_clear b d cut _ (psiChartSeries_scaled g₂ n₀ row col u e hb hd hu h0 hp) hh t

#print axioms psiChartSeries_clear
end
end Q484.Signed.Direct
