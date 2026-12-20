import Q484.QuantFull.MixedLeft
import Q484.MixedFull.PhysicalRegister
namespace Q484.QuantTheta
open Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut
open Q484.ChartPhysical
open scoped Classical Fin.CommRing Matrix
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [Fintype A] [DecidableEq A]
  {d N J k m : ℕ} [NeZero N] {β F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "Y" => JetIndex d J × FullGrid A N
local notation "X" => JetIndex d J × G

theorem mixedLeftRows (e : Fin d ≃ Letter A) (M : Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (a : BoundedFrequency d m → FullGrid A N → (Fin d → ℕ) → F)
    (bad : BoundedFrequency d m → Finset (FullGrid A N))
    {deleted : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : ∀ w, Fintype.card (JetIndex d J) * (bad w).card ≤ deleted)
    (hrow : ∀ w, ∀ y ∉ bad w, ∀ j, (∑ i, j i) < J →
      ‖τ (a w y j) - mixedMode e M w y j‖ ≤ ε) :
    let ix := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (mixedOrder e N)
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    ∀ (r : Fin k × β) (w : BoundedFrequency d m),
    ∃ D B : Matrix X X ℂ, ((productJet J (a w)).submatrix ix ix).map τ =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
        (fun _ => M) J r w + D + B ∧
      D.rank ≤ deleted ∧ ∀ i j, ‖B i j‖ ≤ ε := by
  apply mixedLeft e M τ ζ hζ (fun w => productJet J (a w))
  intro w
  obtain ⟨D,B,h,hD,hB⟩ := physicalRegister_split J τ (a w)
    (fun y => realPhase (gridPoint (fullGridEquiv A N y ∘ e)) (-w.val))
    (M *ᵥ (fun j => -(w.val j : ℂ))) (bad w) hε (hrow w)
  exact ⟨D,B,h,hD.trans (hbad w),hB⟩

#print axioms mixedLeftRows
end
end Q484.QuantTheta
