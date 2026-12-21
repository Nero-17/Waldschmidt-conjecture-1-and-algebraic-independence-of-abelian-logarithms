import Q484.Spectral.StationStep
import Q484.Spectral.StepRestriction
namespace Q484.Spectral
open Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualNodeStep29 {s d : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
    {C H : Type} [Fintype C] [Fintype H]
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues)
    (c h : ℝ) (hc : c ≤ U) (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (γ : Γ)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (V : Fin s → Bool → Matrix H H ℂ) (A B : Fin s → Matrix (C × H) (C × H) ℂ)
    (form : ∀ j : Fin s, ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * V j (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A j else B j) u v)
    (hA : ∀ j, ((A j).rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : ∀ j, ((B j).rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    ∀ j : Fin s, (F.projected γ).value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h j.rev.val * log 2 / F.scale) := by
  intro j
  obtain ⟨X,hX⟩ := stepRestriction M R L j (V j) (A j) (B j) (form j)
  rw [hX]
  exact ((F.projected γ).placeExplicit (stepSite j) (correctionTarget C H)
    (transferInput s d C H) X (actualStep (V j) (A j) (B j))).trans
    (F.step lower tree extn wires c h hc hcard haux γ j (V j) (A j) (B j) (hA j) (hB j))

#print axioms actualNodeStep29
end Q484.Spectral
