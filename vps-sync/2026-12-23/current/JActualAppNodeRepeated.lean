import Q484.Spectral.StationStep
import Q484.Spectral.RepeatedStepCost
namespace Q484.Spectral
open Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualNodeRepeated29 {s d : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
    {C H : Type} [Fintype C] [Fintype H] [DecidableEq C]
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues)
    (c h : ℝ) (hc : c ≤ U) (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (γ : Γ)
    (V : (Fin s → Fin 2) → ℕ → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (ρ : ℕ) (hr : (ρ : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (bit : ∀ j : Fin s, ∀ w w' : Fin s → Fin 2, w j.rev = w' j.rev →
      V w j.rev.val = V w' j.rev.val ∧ B w j.rev.val = B w' j.rev.val)
    (rank : ∀ j : Fin s, ∀ w, (B w j.rev.val).rank ≤ ρ) :
    ∀ j : Fin s, (F.projected γ).value (transferInput s d C H)
      (chainFactor (fun w i => Matrix.kronecker (1 : Matrix C C ℂ) (V w i) + B w i)
        R L (.inl j)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h j.rev.val * log 2 / F.scale) := by
  intro j
  refine repeatedStepCost V B R L j (bit j) (rank j)
    ((F.projected γ).value (transferInput s d C H))
    ((F.projected γ).placed (stepSite j) (correctionTarget C H))
    ((F.projected γ).placeExplicit _ _ _) _ ?_
  intro W A D ha hd
  exact F.step lower tree extn wires c h hc hcard haux γ j W A D
    ((show (A.rank : ℝ) ≤ (ρ : ℝ) by exact_mod_cast ha).trans hr)
    ((show (D.rank : ℝ) ≤ (ρ : ℝ) by exact_mod_cast hd).trans hr)
#print axioms actualNodeRepeated29
end Q484.Spectral
