import Q484.Unnumbered20.OriginalShared
import Q484.Spectral.SampleTraceRound

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Criterion Real
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

theorem streamRatio1924 (s d t b q : ℕ)
    (support : ChainEntries s d t → Finset ℤ)
    (coeff : ChainEntries s d t → ℤ → ℤ)
    (G : StationStreams s d t → ℝ) :
    let Y := originalIndicator (@edgeSupport s t) (edgeAlphabet d) (siteBasis s d t)
      (incidentEquiv s d t)
    let R := fun z => dyadicTrunc (support z) (coeff z) b
    let E := streamEntries s d t
    let P := (groupLegs s d t).symm
    log (1 + 3 * (frob (Y - R ∘ P - (G ∘ E.symm) ∘ P) / frob Y)) / log 2 +
        (b : ℝ) / (b + (q : ℝ)) =
      log (1 + 3 * (frob (identityPower s d t ∘ E - R ∘ E - G) /
        frob (identityPower s d t ∘ E))) / log 2 + (b : ℝ) / (b + (q : ℝ)) := by
  intro Y R E P
  have normEq : frob Y = frob (identityPower s d t ∘ E) := by
    unfold Y E
    rw [original_shared_identity, frob_relabel, frob_relabel]
  rw [normEq]
  unfold Y E P
  rw [original_shared_error]

#print axioms streamRatio1924
end Q484.Spectral
