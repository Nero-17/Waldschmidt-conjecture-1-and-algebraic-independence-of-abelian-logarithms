import Q484.SignedFull.DirectPsiRawManyEndpoint
import Q484.FourierCut.JetValue
import Q484.FourierCut.Polynomial
import Q484.Local.WeightedLetterIdentity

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

theorem pureRawJet (v : Fin d → Fin d → ℂ) (p : Fin d → ℂ)
    (z : (Fin d → ℂ) → Unit × P L → ℂ)
    (g : MvPolynomial (PsiGenerator I J) F → (Fin d → ℂ) → ℂ)
    (h0 : ∀ s, g s 0 = σ (eval (rawPsiPoint x c row col u ρ) s))
    (hD : ∀ (w : Fin d → ℂ) s, ∀ᶠ a in 𝓝 (0 : ℂ),
      HasDerivAt (fun b : ℂ => g s (b • w))
        (∑ i, w i * g (∑ j, rawPsiManyField n g₂ t row col e i j * pderiv j s) (a • w)) a)
    (ha : ∀ j : Unit × P L, AnalyticAt ℂ (g (psiChartPoly axis (X j))) 0)
    (he : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ j : Unit × P L,
      z (p + ∑ i, w i • v i) j = g (psiChartPoly axis (X j)) w)
    (q : MvPolynomial (Unit × P L) F)
    (hf : AnalyticAt ℂ (conjugatePolynomial σ q z) p) (k : Fin d → ℕ) :
    σ (letterCoeff q (rawPsiManyCoord x n g₂ c t row col e u ρ axis) k) =
      holoMultiDeriv v k (conjugatePolynomial σ q z) p / ∏ j, ((k j).factorial : ℂ) := by
  haveI : Finite (Sigma L) := Finite.of_injective axis axis.injective
  have hs : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ j : Unit × P L,
      HasSum (fun l => σ (rawPsiManyCoord x n g₂ c t row col e u ρ axis j l) *
        ∏ i, w i ^ l i) (g (psiChartPoly axis (X j)) w) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨r,hr,hh⟩ := algebraicJet_series σ
      (fun i s => ∑ b, rawPsiManyField n g₂ t row col e i b * pderiv b s)
      (eval (rawPsiPoint x c row col u ρ)) g h0 hD _ (ha j)
    filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℂ) hr] with w hw
    exact hh w (by simpa using hw)
  symm
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (k j)).ne'
  apply holoMultiDeriv_eq_coeff
    (fun l => σ (letterCoeff q (rawPsiManyCoord x n g₂ c t row col e u ρ axis) l)) v p hf
  filter_upwards [hs,he] with w hw hew
  apply letterCoeff_sum σ q _ w
  intro j
  rw [hew j]
  exact hw j

#print axioms pureRawJet
end
end Q484.JointCrystal
