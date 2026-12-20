import Q484.CrystalFull.JointPhaseCurve
import Q484.JointCrystal.CurveBoxTargets
import Q484.JointCrystal.CurveBoxBasis

namespace Q484.CrystalFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Stopping Q484.Upper Q484.Readout
open Q484.Crystal Q484.Height Q484.JointCrystal
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem joint_phase_tensor {β G K I : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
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
    (ζ : K) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (q a))
    (s : Finset (Fin k))
    (u : Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) :
      Set ((Fin k → Fin d) → ZMod N))) × (Fin k × β → JetIndex d J × G)),
    let sign := (-1 : ℤ)^(k-s.card)
    let fr := globalRegister q hq idx (uniformPick (activeEmbedding idx (targetGridKey e coord p))) J
    globalJetIdeal τ (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) m₀ L J (((-sign : ℤ) : ℂ) • (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h))) (ζ ^ (-sign))
      (fun a => M a.1) q u.1.val u.2 =
    phaseAction (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) m₀ L (couplingPhase Finset.univ
      (coordinatePhase (gridCoefficient (collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) (targetGridEmbedding e coord)
        (globalLabelValue S coord) (fun r i => if (coord i).1 = r then tensorPower k (rawFrame U B mark) (coord i).2 else 0) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p))
      s (globalPassiveLabels (targetGridLabels e S β) fr u)) := by
  intro M h e ζ hζ q hq s u
  have eq := joint_phase_curve a U B mark c e S coord idx p τ m₀ L J ζ hζ q hq s u
  have hd : ∀ y, pureCoordinates k (rawFrame U B mark ∘ a) (e.symm y) =
      tensorPower k (rawFrame U B mark) y := by
    intro y
    rw [← curveBoxBasis_transform a U B mark c k,curveBoxSample]
    exact congrArg (tensorPower k (rawFrame U B mark)) (e.apply_symm_apply y)
  simp only [hd] at eq
  exact eq

end Q484.CrystalFull
