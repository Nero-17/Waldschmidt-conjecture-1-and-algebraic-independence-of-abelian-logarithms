import Q484.Spectral.IncidentProduct
import Q484.Tensor.ProbeOriginalData
import Q484.Criterion.StreamApprox

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Criterion
open scoped Classical

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

theorem original_shared_identity (s d t : ℕ) :
    originalIndicator (@edgeSupport s t) (edgeAlphabet d) (siteBasis s d t)
      (incidentEquiv s d t) = identityPower s d t ∘ (groupLegs s d t).symm := by
  funext x
  have agree : (∃ a : ∀ e : SharedEdge s t, edgeAlphabet d e,
      ∀ i e (h : i ∈ edgeSupport e), incidentEquiv s d t i (x i) e h = a e) ↔
      grouped s d t (identityPower s d t) x = 1 := by
    rw [← allEdgesAgree]
    constructor
    · rintro ⟨a,ha⟩ e i hi
      exact (ha i e hi).trans (ha (.inl 0) e trivial).symm
    · intro h
      exact ⟨fun e => incidentEquiv s d t (.inl 0) (x (.inl 0)) e trivial,
        fun i e hi => h e i hi⟩
  unfold originalIndicator
  rw [Function.comp_apply]
  unfold grouped at agree
  rw [Complex.ofReal_eq_one] at agree
  split
  · next h => exact (agree.mp h).symm
  · next h =>
      have hn := mt agree.mpr h
      unfold identityPower at hn ⊢
      split <;> simp_all

theorem original_shared_error (s d t : ℕ) (Z : ChainEntries s d t → ℝ)
    (G : StationStreams s d t → ℝ) :
    frob (originalIndicator (@edgeSupport s t) (edgeAlphabet d) (siteBasis s d t)
      (incidentEquiv s d t) - Z ∘ (groupLegs s d t).symm -
      (G ∘ (streamEntries s d t).symm) ∘ (groupLegs s d t).symm) =
    frob (identityPower s d t ∘ streamEntries s d t - Z ∘ streamEntries s d t - G) := by
  rw [original_shared_identity]
  change frob ((identityPower s d t - Z - G ∘ (streamEntries s d t).symm) ∘
    (groupLegs s d t).symm) = _
  rw [frob_relabel, ← frob_relabel (streamEntries s d t)]
  congr 1

#print axioms original_shared_identity
#print axioms original_shared_error
end Q484.Unnumbered20


