import Q484.Unnumbered20.NormalPlacedStep
import Q484.Unnumbered20.NormalTransfer
import Q484.Unnumbered20.FourLegScale
import Q484.Spectral.TargetGeometry


namespace Q484.Unnumbered20
open Real Q484.Spectral Q484.Tensor
open scoped Classical

set_option maxHeartbeats 2600000 in
theorem normalFourLeg {S C H : Type} [Fintype S] [Fintype C] [Fintype H]
    (G : OrdinarySystem S) (p : Bool × Bool → S)
    (z : S → ℝ × ℝ) (a U ℓ u c h : ℝ) {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : Q484.Spectral.fixedTerminalFlux targets)
    {f : ProbeImage} (hf : targetImages targets f) (normal : ProbeNormal f.cost z G a)
    (hu : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hproj : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 < a) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h)
    (horiz : cartesianLength (z (p (false,false))) (z (p (true,true))) = u)
    (incl : cartesianLength (z (p (false,true))) (z (p (true,false))) = ℓ)
    (left : cartesianLength (z (p (false,false))) (z (p (false,true))) ≤ (U^20)⁻¹)
    (right : cartesianLength (z (p (true,false))) (z (p (true,true))) ≤ (U^20)⁻¹)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    G.placed p (correctionTarget C H) (actualStep L A B) ≤
      exp ((u*c+ℓ*h+ℓ*(U^100)⁻¹)*log 2/a) := by
  have hu₀ : 0 ≤ u := by
    rw [← horiz]
    exact Real.sqrt_nonneg _
  have hl₀ : 0 ≤ ℓ := (by positivity : 0 ≤ (U^4)⁻¹).trans hl
  obtain ⟨Q,b,small⟩ := (targetGeometry targets ord).normal f hf (Bool × Bool) (fun i => z (p i))
  have hs := four_leg_scale (fun i => z (p i)) targets ord ext terminal f hf small hu hl incl left right
  refine normal_placed_transfer (w := u*c+ℓ*h+ℓ*(U^100)⁻¹) normal small p id rfl
    (correctionTarget C H) (actualStep L A B) ha (by positivity) ?_
  intro hb
  exact normalPlacedStep Q id Function.surjective_id (fun i => z (p i)) b U ℓ u c h ord hf
    small hu hl hproj hd hc hb hs horiz incl left right hcard haux L A B hA hB

#print axioms normalFourLeg
end Q484.Unnumbered20

