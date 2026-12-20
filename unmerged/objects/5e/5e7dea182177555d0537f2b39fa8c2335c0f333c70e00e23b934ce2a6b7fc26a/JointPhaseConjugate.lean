import Q484.CrystalFull.JointPhaseTensor
import Q484.JointCrystal.CurveBoxTargets
import Q484.JointCrystal.CurveBoxDual

namespace Q484.CrystalFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Stopping Q484.Upper Q484.Readout
open Q484.Crystal Q484.Height Q484.JointCrystal
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem joint_phase_conjugate {β K I : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K]
    [LinearOrder I] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N d k m r : ℕ} [NeZero N]
    (a : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (mark : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)
    (S : AddSubgroup ((Fin k → Col I (PairIndex I)) → ZMod N))
    (coord : Fin m ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) × (Fin k → Col I (PairIndex I)))
    (idx : Fin r ≃ Fin k × β × Fin d) (p : Fin m) (τ : K →+* ℂ) (m₀ L J : ℕ) :
    let M := fun _ : Fin k => curveBoxBasis a U B mark c
    let h := pureCoordinates k (Q484.JointCrystal.jetDirection I (PairIndex I) ℂ ∘ a)
    let e := Equiv.arrowCongr (Equiv.refl (Fin k)) a
    ∀
    (ζ : K) (κ : (ZMod N)ˣ) (_hζ : τ ζ = ZMod.stdAddChar κ.val)
    (T : Matrix (Fin d) (Fin d) (ZMod N)) (hT : IsUnit T)
    (s : Finset (Fin k))
    (u : Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) :
      Set ((Fin k → Fin d) → ZMod N))) × (Fin k × β → JetIndex d J × Multiplicative (Fin d → ZMod N))),
    let q := fun _ : Fin k × β => curveBoxDual T hT κ
    let hq := fun _ : Fin k × β => curveBoxDual_bijective T hT κ
    let sign := (-1 : ℤ)^(k-s.card)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    globalJetIdeal τ (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) m₀ L J (((-sign : ℤ) : ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) ((ζ ^ (κ⁻¹).val.val) ^ (-sign))
      (fun a => M a.1) q u.1.val u.2 =
    phaseAction (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) m₀ L (couplingPhase Finset.univ
      (coordinatePhase (gridCoefficient (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (fun r i => if (coord i).1 = r then tensorPower k (rawFrame U B mark) (coord i).2 else 0) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p))
      s (globalPassiveLabels (targetGridLabels e S β) fr u)) := by
  intro M h e ζ κ hζ T hT s u q hq
  have hp (n : ℕ) : (ZMod.stdAddChar κ.val) ^ n = ZMod.stdAddChar (κ.val * (n : ZMod N)) := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul, ih.symm, pow_succ]
  have hz : τ (ζ ^ (κ⁻¹).val.val) = ZMod.stdAddChar (1 : ZMod N) := by
    rw [map_pow,hζ,hp,ZMod.natCast_zmod_val]
    exact congrArg (fun x : ZMod N => ZMod.stdAddChar x) κ.val_inv
  exact joint_phase_tensor a U B mark c S coord idx p τ m₀ L J _ hz q hq s u

end Q484.CrystalFull

