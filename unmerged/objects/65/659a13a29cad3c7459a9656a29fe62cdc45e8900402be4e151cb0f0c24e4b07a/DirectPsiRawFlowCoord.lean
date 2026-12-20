import Q484.SignedFull.DirectPsiRawEndpoint
import Q484.HeightFull.HJetDerivation
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid MvPolynomial Q484.Readout Q484.Height.MarkedProjection
set_option maxHeartbeats 2000000
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (n : ℕ) (g₂ : F) (c t : I → F)
    (row col : J → I) (e : Fin d ≃ Col I J)
    (u : I → Fin 3 → F) (ρ : J → Bool → F)
    [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

theorem rawPsiCoord_flow (j : Unit × P L) :
    rawPsiCoord x n g₂ c t row col e u ρ axis j =
    algebraicJet (fun i => hjetField (rawPsiField n g₂ t row col e) i)
      (eval (rawPsiPoint x c row col u ρ)) ((psiChartVar axis j).elim 1 X) := by
  funext k
  unfold rawPsiCoord psiChartPoly
  rw [aeval_X]
  have h (W : Fin d → PsiGenerator I J → MvPolynomial (PsiGenerator I J) F) :
      (fun i => ⇑(hjetField W i)) = (fun i p => ∑ b, W i b * pderiv b p) := by
    funext i p
    exact hjetField_apply W i p
  rw [h]

theorem psiRawFlow_X {V : Type} [Fintype V] (W : Fin d → V → MvPolynomial V F)
    (i : Fin d) (j : V) : aeval X (W i j) = hjetField W i (X j) := by
  rw [hjetField_X]
  simp

#print axioms rawPsiCoord_flow
#print axioms psiRawFlow_X
end Q484.Signed.Direct
