import Q484.HeightComplex.ModeRows
import Q484.JointCrystal.ManyNodeAllFrequency
namespace Q484.JointCrystal
open Q484.Height Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical Q484.QuantTheta
open scoped Classical Matrix
set_option maxHeartbeats 1400000
variable {d N J m : ℕ} [NeZero N] {F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodeTransportedMode (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (D : Matrix (Fin d) (Fin d) ℂ) (w : BoundedFrequency d m)
    (κ : (ZMod N)ˣ) (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Fˣ)
    (hχ : ∀ x y : G, (χ x y : F) = ζ ^ (∑ i, x.toAdd i * y.toAdd i).val)
    (a : G → (Fin d → ℕ) → F) (bad : Finset G) {δ : ℝ} (hδ : 0 ≤ δ)
    (hrow : ∀ y ∉ bad, ∀ j, (∑ i, j i) < J →
      ‖τ (a y j) - hpMode D w (curveBoxTransport M hM y.toAdd) j‖ ≤ δ) :
    ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      (physicalRegister J a).map τ =
        globalShiftLetter J (fun y => τ (globalShiftChar χ (curveBoxDual M hM κ)
          (curveBoxDual_bijective M hM κ) (fun j => -(w.val j : ZMod N)) y : F))
          (D *ᵥ (fun j => -(w.val j : ℂ))) + L + E ∧
      L.rank ≤ Fintype.card (JetIndex d J) * bad.card ∧ ∀ i j, ‖E i j‖ ≤ δ := by
  refine physicalRegister_split J τ a _ _ bad hδ ?_
  intro y hy j hj
  have ht := hrow y hy j hj
  have hp := curveBoxPhase M hM κ τ ζ hζ χ hχ (-w.val) y
  rw [curvePhaseGrid] at hp
  simp only [Pi.neg_apply, Int.cast_neg] at hp
  rw [stationJetCoeff, hp]
  simpa only [hpMode,residuePhase, Pi.neg_apply, Int.cast_neg, dotProduct] using ht

#print axioms manyNodeTransportedMode
end Q484.JointCrystal
