import Q484.QuantFull.MixedLeftRows
import Q484.CompareFull.AutoFrequency
import Q484.CompareFull.AutoCharacter
import Q484.QuantFull.ReceivingDeleted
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

theorem receivingLeft [Fintype β] [DecidableEq β] [NumberField F] (e : Fin d ≃ Letter A) (M : Matrix (Fin d) (Fin d) ℂ)
    (σ : F →ₐ[ℚ] ℂ) (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ^N=1)
    (a : BoundedFrequency d m → FullGrid A N → (Fin d → ℕ) → F)
    (bad : Finset (FullGrid A N)) {ε : ℝ} (hε : 0 ≤ ε)
    (hrow : ∀ w, ∀ y ∉ bad, ∀ j, (∑ i, j i) < J →
      ‖σ (a w y j) - mixedMode e M w y j‖ ≤ ε) :
    let ix := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (mixedOrder e N)
    ∀ (r : Fin k × β) (w : BoundedFrequency d m),
    ∃ D B : Matrix X X ℂ, ((productJet J (a w)).submatrix ix ix).map σ.toRingHom =
      autoFrequency N (fun _ : Fin k => M) J r w + D + B ∧
      D.rank ≤ Fintype.card (JetIndex d J)*bad.card ∧ ∀ i j, ‖B i j‖ ≤ ε := by
  intro ix r w
  obtain ⟨χ,_,_,hval⟩ := divisionCharacter d σ.toRingHom ζ hζ hroot
  rw [← frequencyIdeal_eq_auto σ ζ hζ χ hval (fun _ : Fin k => M) J r w]
  exact mixedLeftRows (J:=J) e M σ.toRingHom ζ hζ a (fun _ => bad) hε
    (fun _ => le_rfl) hrow χ hval r w

#print axioms receivingLeft
end
end Q484.QuantTheta
