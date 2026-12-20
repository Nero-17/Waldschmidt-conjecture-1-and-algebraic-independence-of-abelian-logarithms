import Q484.SignedFull.DirectPsiTotalDegree
import Q484.SignedFull.DirectPsiCorrectionDegree
import Q484.SignedFull.DirectPsiPieceDegree
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial
variable {I J F : Type} [Field F] [CharZero F]
    (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    {K : PsiAxis I → Type} (e : Sigma K ≃ J)
theorem psiChartSeries_degree (p : MvPolynomial (Unit × P K) F) :
    PsiLayerDegree (psiChartSeries g₂ n₀ row col u e p) 2 p.totalDegree :=
  psiTotal_degree e row col _ _ (directPsiShift_degree n₀ g₂)
    (psiCorrection_degree g₂ n₀ row col u) p
theorem psiChartSeries_piece_degree [Fintype I] [Fintype J] [Nonempty (MarkParam I J)]
    (p : MvPolynomial (Unit × P K) F) (c : I → F) (cut : ℕ) :
    let T := psiChartSeries g₂ n₀ row col u e p
    ∀ h ∈ Finset.range (cut+1), ∀ t ∈ chosenTotalTerms T h,
      ∀ m ∈ (chosenTotalCoeff T h t).support,
      (directPsiPiece c (chosenTotalIndex h t) (chosenTotalCoeff T h t) m).totalDegree +
        (psiFixedPoly F m).totalDegree ≤ 3*cut + p.totalDegree := by
  intro T h hh t _ m hm
  refine (directPsiPiece_degree_add c (chosenTotalIndex h t) (chosenTotalCoeff T h t) m hm).trans ?_
  have hd : (chosenTotalCoeff T h t).totalDegree ≤ 2*h + p.totalDegree :=
    psiChartSeries_degree g₂ n₀ row col u e p h t
  have := Finset.mem_range.mp hh
  omega
#print axioms psiChartSeries_piece_degree
end Q484.Signed.Direct

