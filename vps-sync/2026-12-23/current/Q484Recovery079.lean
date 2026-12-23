import Q484Recovery075
import Q484.Spectral.StationBudget
import Q484.Spectral.PolynomialCost
namespace Q484.Spectral.StationFamily
open Polynomial Real
open scoped Classical
set_option maxHeartbeats 3000000

theorem recovery079 {s d ρ : ℕ} {C H : Type} [Fintype C] [Fintype H]
    {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues)
    (c h : ℝ) (hc : c ≤ U) (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (γ : Γ) (j : Fin s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (V : Bool → Matrix H H GaussianInt[X])
    (P : Bool → Matrix (C × H) (Fin ρ) GaussianInt[X])
    (Q : Bool → Matrix (Fin ρ) (C × H) GaussianInt[X])
    (model : ∀ w, M w j.rev.val =
      polynomialStep (V (decide (w j.rev = 1))) (P (decide (w j.rev = 1)))
        (Q (decide (w j.rev = 1))))
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (F.projected γ).value (transferInput s d C H)
      (chainFactor (fun w i => (M w i).map (gaussianEval f (l+m) z)) R L (.inl j)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h j.rev.val * log 2 / F.scale) := by
  refine polynomialCost M R L j V P Q model f l m z hz
    ((F.projected γ).value (transferInput s d C H))
    ((F.projected γ).placed (stepSite j) (correctionTarget C H))
    ((F.projected γ).placeExplicit (stepSite j) (correctionTarget C H)
      (transferInput s d C H)) _ ?_
  intro A B hA hB
  exact F.step lower tree extn wires c h hc hcard haux γ j _ A B
    ((Nat.cast_le.mpr hA).trans hrank) ((Nat.cast_le.mpr hB).trans hrank)
end Q484.Spectral.StationFamily
