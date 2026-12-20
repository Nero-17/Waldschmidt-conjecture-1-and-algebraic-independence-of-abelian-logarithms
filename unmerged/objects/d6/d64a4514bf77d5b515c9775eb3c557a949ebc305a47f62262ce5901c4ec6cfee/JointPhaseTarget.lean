import Q484.Smooth.GlobalCouplingUniform
import Q484.Stopping.TargetDirectionValue

namespace Q484.CrystalFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Stopping Q484.Upper Q484.Main Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

theorem joint_phase_target {β G K V : Type} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    [AddCommGroup V] [Module ℂ V] {N d k m r n : ℕ} [NeZero N]
    (a : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (S : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N))
    (coord : Fin m ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) (Fin k → β)) × (Fin k → Letter (Fin n)))
    (idx : Fin r ≃ Fin k × β × Fin d) (p : Fin m) (τ : K →+* ℂ) (m₀ L J : ℕ) :
    let M := fun _ : Fin k => shiftBasisMatrix a period t mark
    let h := pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter a)
    let e := targetWord k a
    ∀
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) → K) (hv : ∀ c j, τ (v c j) = (expandMatrix (fullSelectionIndices (Fin k) (β × Fin d)) (fullDirectionMatrix β h)) c j)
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
        (globalLabelValue S coord) (fun r i => if (coord i).1 = r then sample k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) (t mark) (coord i).2 else 0) (globalBothRest M h S))
        (uniformGridOffset e coord idx p J) (targetGridEmbedding e coord p))
      s (globalPassiveLabels (targetGridLabels e S β) fr u)) := by
  intro M h e v hv ζ hζ q hq s u
  rw [← target_direction_value a period t mark coord]
  exact globalCoupling_uniform M h e S coord idx p τ m₀ L J v hv ζ hζ q hq s u

end Q484.CrystalFull
