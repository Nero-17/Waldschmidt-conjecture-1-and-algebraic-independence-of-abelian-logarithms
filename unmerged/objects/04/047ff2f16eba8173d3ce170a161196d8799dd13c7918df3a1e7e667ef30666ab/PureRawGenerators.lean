import Q484.JointCrystal.PureRawChart
import Q484.JointCrystal.PureRawDirectional
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.FourierCut Q484.Local
open Filter Topology MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192

variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* ℂ) (n : ℕ) (g₂ : PsiAxis I → F)
    (c t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
    (u : I → Fin 3 → F) (ρ : J → Bool → F)
    [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

theorem pureRawGenerators (v : Fin d → Fin d → ℂ) (p : Fin d → ℂ)
    (V : (Fin d → ℂ) → Values (F := ℂ) L)
    (z : (Fin d → ℂ) → Unit × P L → ℂ)
    (hz : ∀ j, AnalyticAt ℂ (fun y => z y j) p)
    (he : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), z (p + ∑ i, w i • v i) = affine (V w))
    (h0 : ∀ j, psiChartValues axis (V 0) j = σ (rawPsiPoint x c row col u ρ j))
    (hd : ∀ (w : Fin d → ℂ) j, ∀ᶠ a in 𝓝 (0 : ℂ),
      HasDerivAt (fun b : ℂ => psiChartValues axis (V (b • w)) j)
        (∑ i, w i * eval (psiChartValues axis (V (a • w)))
          (MvPolynomial.map σ (rawPsiManyField n g₂ t row col e i j))) a)
    :
    ∀ (q : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
    σ (letterCoeff q (rawPsiManyCoord x n g₂ c t row col e u ρ axis) k) =
      holoMultiDeriv v k (conjugatePolynomial σ q z) p / ∏ j, ((k j).factorial : ℂ) := by
  exact pureRawChart x σ n g₂ c t row col e u ρ axis v p V z hz he h0
    (pureRawDirectional σ n g₂ t row col e axis V hd)
#print axioms pureRawGenerators
end
end Q484.JointCrystal
