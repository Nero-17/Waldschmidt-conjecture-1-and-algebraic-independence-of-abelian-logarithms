import JActualAppNodePoly
import JActualAppNodeSaving
import JActualAppChainExpense
import Q484.Spectral.StationLast
namespace Q484.Spectral
open Real Polynomial
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualNodeRate29 {s d t : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
    {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues)
    (c h : ℝ) (hc : c ≤ U) (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (γ : Γ)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (ρ : ℕ) (hr : (ρ : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (V : Fin s → Bool → Matrix H H GaussianInt[X])
    (P : Fin s → Bool → Matrix (C × H) (Fin ρ) GaussianInt[X])
    (D : Fin s → Bool → Matrix (Fin ρ) (C × H) GaussianInt[X])
    (model : ∀ j : Fin s, ∀ w, M w j.rev.val =
      polynomialStep (V j (decide (w j.rev = 1))) (P j (decide (w j.rev = 1)))
        (D j (decide (w j.rev = 1))))
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0) 
    (data w : ℝ) (hdim : c + h ≤ (s : ℝ) + data + (U^100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2*h)
    (hideal : (t : ℝ) * ((∑ i ∈ Finset.range s,
      idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) + data) ≤ w) :
    (F.projected γ).value (extendedBasis s d t)
      (extendTensor (chainOutput (fun u i => (M u i).map (gaussianEval f (l+m) z)) R L)) ≤
      exp ((w - t * ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2) / 2) * log 2 / F.scale) := by
  have last := F.last γ (wires γ).1 c h hcard haux
    (fun u i => (M u i).map (gaussianEval f (l+m) z)) R L
  have step := actualNodePoly29 F lower tree extn wires c h hc hcard haux
    γ M R L ρ hr V P D model f l m z hz
  have saving := actualNodeSaving29 F.hs (le_trans (by norm_num) F.hu)
    F.hsU hdim hgap hideal
  exact actualChainExpense29 (t := t) (fun u i => (M u i).map (gaussianEval f (l+m) z))
    R L (F.projected γ) (edgeExpense s (stationAbscissa s U) U c h)
    F.scale w _ F.bounds.1 last step saving
#print axioms actualNodeRate29
end Q484.Spectral
