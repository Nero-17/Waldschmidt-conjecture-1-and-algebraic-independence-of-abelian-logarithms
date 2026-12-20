import Q484.HeightFull.ChosenTotalEval
import Q484.SignedFull.DirectPsiChartSeries
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    {L : Type} [NormedField L] [CompleteSpace L] [IsUltrametricDist L]
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) L)
    (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    {K : PsiAxis I → Type} (e : Sigma K ≃ J)
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

def psiReceived (w : I → Fin 3 → MvPowerSeries (Fin d) L)
    (t : J → Bool → MvPowerSeries (Fin d) L)
    (r : J → MvPowerSeries (Fin d) L) : PsiGenerator I J → MvPowerSeries (Fin d) L
  | .inl (.inr (.inl (.inl i,s))) => w i s
  | .inl (.inr (.inr (j,b))) => φ (C (X (.inr (.inr (j,b))))) * t j b
  | .inl g => φ (C (X g))
  | .inr j => r j

theorem psiChartSeries_sums (w : I → Fin 3 → MvPowerSeries (Fin d) L)
    (t : J → Bool → MvPowerSeries (Fin d) L)
    (r : J → MvPowerSeries (Fin d) L)
    (hw : ∀ i s, chosenTotalSums (PowerSeries.map φ (directPsiShift n₀ g₂ i s)) (w i s))
    (ht : ∀ j b, chosenTotalSums (PowerSeries.map φ (psiCorrection g₂ n₀ row col u j b)) (t j b))
    (hr : ∀ j, chosenTotalSums (PowerSeries.map φ
      (psiInverse (.inr (col j)) (directPsiShift n₀ g₂ (row j) 1))) (r j))
    (p : MvPolynomial (Unit × P K) F) :
    chosenTotalSums (PowerSeries.map φ (psiChartSeries g₂ n₀ row col u e p))
      (eval₂Hom (φ.comp (C.comp C)) (psiReceived φ w t r) (psiChartPoly e p)) := by
  refine chosenTotalSums.eval φ (C.comp C)
    (psiSubstitution row col (directPsiShift n₀ g₂) (psiCorrection g₂ n₀ row col u))
    (psiReceived φ w t r) ?_ (psiChartPoly e p)
  have hi (g : ChosenGenerator I J) :
      chosenTotalSums (PowerSeries.map φ (psiInitial g)) (φ (C (X g))) := by
    rw [psiInitial,PowerSeries.map_C]
    exact chosenTotalSums.C _
  rintro ((a | (⟨i|i,s⟩ | ⟨j,b⟩)) | j)
  · exact hi _
  · exact hw i s
  · exact hi _
  · rw [psiSubstitution,map_mul]
    exact (hi _).mul (ht j b)
  · exact hr j

#print axioms psiChartSeries_sums
end
end Q484.Signed.Direct
