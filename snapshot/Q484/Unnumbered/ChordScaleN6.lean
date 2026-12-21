import Q484.Unnumbered.ChordOpenN6

namespace Q484.Unnumbered
set_option maxHeartbeats 1600000

theorem chord_scale_forward {K : Type} [CommRing K] (P Q R : Fin 3 → K)
    (a b c : K) (h : chordCleared P Q R) :
    chordCleared (a • P) (b • Q) (c • R) := by
  unfold chordCleared at *
  simp only [Pi.smul_apply, smul_eq_mul] at *
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · linear_combination (a^3*b^3*c) * h₁
  · linear_combination (a^2*b*c) * h₂

theorem chord_scale {K : Type} [Field K] (P Q R : Fin 3 → K)
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    chordCleared (a • P) (b • Q) (c • R) ↔ chordCleared P Q R := by
  refine ⟨fun h => ?_, chord_scale_forward P Q R a b c⟩
  simpa only [smul_smul, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb,
    inv_mul_cancel₀ hc, one_smul] using
      chord_scale_forward _ _ _ a⁻¹ b⁻¹ c⁻¹ h

#print axioms chord_scale
end Q484.Unnumbered
