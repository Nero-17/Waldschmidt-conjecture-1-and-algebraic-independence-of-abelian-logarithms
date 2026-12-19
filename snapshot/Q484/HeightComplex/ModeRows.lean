import Q484.HeightComplex.ModeIdeal
import Q484.MixedFull.PhysicalRegister
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open scoped Classical Matrix
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {d N J k m : ℕ} [NeZero N] {β F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "A₀" => JetIndex d J × G

theorem hpLeftRows (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (a : (Fin k × β) × BoundedFrequency d m → (Fin d → ZMod N) → (Fin d → ℕ) → F)
    (bad : Fin k × β → BoundedFrequency d m → Finset G)
    {deleted : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ r w, Fintype.card (JetIndex d J) * (bad r w).card ≤ deleted)
    (hrow : ∀ r w, ∀ y ∉ bad r w, ∀ j, (∑ i, j i) < J →
      ‖τ (a (r,w) y.toAdd j) - hpMode (M r.1) w y.toAdd j‖ ≤ ε) :
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    ∀ (r : Fin k × β) (w : BoundedFrequency d m),
    ∃ D B : Matrix A₀ A₀ ℂ, (productJet J (fun x : G => a (r,w) x.toAdd)).map τ =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
        (fun t => M t.1) J r w + D + B ∧
      D.rank ≤ deleted ∧ ∀ i j, ‖B i j‖ ≤ ε := by
  intro χ hχ r w
  obtain ⟨D,B,h,hD,hB⟩ := physicalRegister_split J τ (fun x : G => a (r,w) x.toAdd)
    (fun y => realPhase (gridPoint (residuePoint y.toAdd)) (-w.val))
    (M r.1 *ᵥ (fun j => -(w.val j : ℂ))) (bad r w) hε (hrow r w)
  refine ⟨D,B,?_,hD.trans (hbad r w),hB⟩
  have he : productJet J (fun g : G => hpMode (M r.1) w g.toAdd) =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective (fun t => M t.1) J r w :=
    hpModeIdeal (M r.1) τ ζ hζ χ hχ r w J
  rw [← he]
  exact h

#print axioms hpLeftRows
end Q484.Height
