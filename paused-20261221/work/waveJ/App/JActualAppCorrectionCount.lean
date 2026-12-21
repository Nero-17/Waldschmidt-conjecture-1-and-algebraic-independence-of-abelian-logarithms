import Q484.Spectral.SweepProfileCost
namespace Q484.Spectral
open Finset
open scoped Classical

theorem actualCorrectionCount29 {r R : ℕ} {l u : ℝ}
    (w : (Fin r → Fin R) → Fin (R^3) → Fin 3) (hw : w ∈ sweepWords l u) :
    (∑ o, (correctionCount (w o) : ℝ)) ≤ (l+u) * (R : ℝ)^(r+3) := by
  obtain ⟨hl,hu⟩ := (mem_filter.mp hw).2
  simp_rw [sweepProfileCorrections w, Nat.cast_add]
  rw [sum_add_distrib]
  refine (add_le_add hl hu).trans_eq ?_
  rw [← add_mul, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, pow_add, mul_comm ((R : ℝ)^3)]

theorem actualProfileCorrections29 {r R : ℕ} {l u : ℝ}
    (p : ↥(sweepProfiles (Fin r → Fin R) (Fin (R^3)) l u)) :
    (∑ o, ((p.val o 1).val + (p.val o 2).val : ℝ)) ≤ (l+u) * (R : ℝ)^(r+3) := by
  obtain ⟨w,hw,he⟩ := mem_image.mp p.property
  rw [← he]
  simpa only [sweepProfileCorrections w, Nat.cast_add] using actualCorrectionCount29 w hw

#print axioms actualProfileCorrections29
end Q484.Spectral
