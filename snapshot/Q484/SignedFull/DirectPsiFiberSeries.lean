import Q484.SignedFull.DirectPsiChartFiber
import Q484.SignedFull.DirectPsiChartSeries

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] [Nonempty (MarkParam I J)]

theorem psiFiberSeries (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    (hu : PowerSeries.constantCoeff u = 1)
    (p : MvPolynomial (Unit × P (psiChartFiber row)) F)
    (φ : F →+* ℂ) (c : I → F) (cut : ℕ) :
    let e := psiChartFiberEquiv row
    let T := psiChartSeries g₂ n₀ row col u e p
    (∀ v : Values (F := ℂ) (psiChartFiber row),
      eval (affine v) (MvPolynomial.map φ p) =
        eval (psiChartValues e v) (MvPolynomial.map φ (psiChartPoly e p))) ∧
    (chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex c cut =
      ∑ h ∈ Finset.range (cut+1), chosenTotalMap c (PowerSeries.coeff h T)) ∧
    ∀ j, psiCorrection g₂ n₀ row col u j true * psiCorrection g₂ n₀ row col u j false = 1 := by
  intro e T
  exact ⟨fun v => (psiChartPoly_eval e φ v p).symm,
    psiChartSeries_cut g₂ n₀ row col u e p c cut, psiCorrection_inv g₂ n₀ row col u hu⟩

#print axioms psiFiberSeries
end
end Q484.Signed.Direct
