import Q484.Spectral.StationStep
import Q484.Spectral.PolynomialCost
namespace Q484.Spectral
open Real Polynomial
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualNodePoly29 {s d : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
    {C H : Type} [Fintype C] [Fintype H]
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
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    ∀ j : Fin s, (F.projected γ).value (transferInput s d C H)
      (chainFactor (fun w i => (M w i).map (gaussianEval f (l+m) z)) R L (.inl j)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h j.rev.val * log 2 / F.scale) := by
  intro j
  refine polynomialCost M R L j (V j) (P j) (D j) (model j) f l m z hz
    ((F.projected γ).value (transferInput s d C H))
    ((F.projected γ).placed (stepSite j) (correctionTarget C H))
    ((F.projected γ).placeExplicit _ _ _) _ ?_
  intro A B ha hb
  exact F.step lower tree extn wires c h hc hcard haux γ j _ A B
    ((show (A.rank : ℝ) ≤ (ρ : ℝ) by exact_mod_cast ha).trans hr)
    ((show (B.rank : ℝ) ≤ (ρ : ℝ) by exact_mod_cast hb).trans hr)

#print axioms actualNodePoly29
end Q484.Spectral
