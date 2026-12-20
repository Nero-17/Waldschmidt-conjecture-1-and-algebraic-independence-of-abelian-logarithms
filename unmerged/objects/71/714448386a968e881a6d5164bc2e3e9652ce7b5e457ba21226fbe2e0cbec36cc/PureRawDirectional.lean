import Q484.SignedFull.DirectPsiRawManyEndpoint
import Q484.Readout.NodePolynomialDirectional
import Q484.HeightFull.HJetDerivation

namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection
open Filter Topology MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (σ : F →+* ℂ) (n : ℕ) (g₂ : PsiAxis I → F)
    (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
    [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

theorem pureRawDirectional (V : (Fin d → ℂ) → Values (F := ℂ) L)
    (hd : ∀ (w : Fin d → ℂ) j, ∀ᶠ a in 𝓝 (0 : ℂ),
      HasDerivAt (fun b : ℂ => psiChartValues axis (V (b • w)) j)
        (∑ i, w i * eval (psiChartValues axis (V (a • w)))
          (MvPolynomial.map σ (rawPsiManyField n g₂ t row col e i j))) a)
    (w : Fin d → ℂ) (s : MvPolynomial (PsiGenerator I J) F) :
    ∀ᶠ a in 𝓝 (0 : ℂ),
      HasDerivAt (fun b : ℂ => eval (psiChartValues axis (V (b • w))) (MvPolynomial.map σ s))
        (∑ i, w i * eval (psiChartValues axis (V (a • w)))
          (MvPolynomial.map σ (∑ j, rawPsiManyField n g₂ t row col e i j * pderiv j s))) a := by
  simpa only [hjetField_apply] using
    nodePolynomial_directional σ (hjetField (rawPsiManyField n g₂ t row col e))
      (fun z => psiChartValues axis (V z)) (by simpa only [hjetField_X] using hd) w s

#print axioms pureRawDirectional
end
end Q484.JointCrystal
