import Q484.SignedFull.DirectPsiCorrectionAgree
import Q484.SignedFull.DirectPsiManyShiftMap
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : PsiAxis I → F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
set_option maxHeartbeats 1400000
theorem chosenManyCorrectionMap (row col : J → I) (S : I → PowerSeries F) (j : J) (sign : Bool) :
    PowerSeries.map (chosenManyActualMap x σ n g₂ u z c)
      (psiCorrection (g₂ (.inl (row j))) n row col (S (row j)) j sign) =
    PowerSeries.map (chosenActualMap x σ n (g₂ (.inl (row j))) u z c)
      (psiCorrection (g₂ (.inl (row j))) n row col (S (row j)) j sign) := by
  apply psiCorrection_map_agree
  · intro a
    rw [chosenManyActualMap_C,chosenActualMap_C]
  · intro a
    cases a with
    | inl a => rw [chosenManyActualMap_log,chosenActualMap_log]
    | inr i => rw [chosenManyActualMap_inv,chosenActualMap_inv]
  · rw [chosenManyActualMap_X,chosenActualMap_X]
    rfl
  · exact chosenManyShiftMap x σ n g₂ u z c (row j)
#print axioms chosenManyCorrectionMap
end Q484.Signed.Direct
