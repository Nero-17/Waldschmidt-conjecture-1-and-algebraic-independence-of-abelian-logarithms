import Mathlib

namespace Q484.U23

/-- Proposition arithtrace (1), lines 445–447. The two conjugate
embeddings lie over the same complex place. -/
theorem archCenterOffPlace {ι P : Type*} [DecidableEq P]
    (place : ι → P) (σ₀ : ι) (chosen : P → Prop)
    (hdistinct : ∀ v, chosen v → v ≠ place σ₀)
    (i : ι) (hi : chosen (place i)) :
    (if place i = place σ₀ then (1 / 2 : ℂ) else 0) = 0 :=
  if_neg (hdistinct _ hi)

theorem archConjugateNotChosen {ι P : Type*}
    (place : ι → P) (σ₀ conjugate : ι) (chosen : P → Prop)
    (hdistinct : ∀ v, chosen v → v ≠ place σ₀)
    (hpair : place conjugate = place σ₀) :
    ¬ chosen (place σ₀) ∧ ¬ chosen (place conjugate) :=
  ⟨fun h => hdistinct _ h rfl, fun h => hdistinct _ h hpair⟩

/-- On an overlapping place the correction uses the displacement
from the center, so the central copy of Z is subtracted separately. -/
theorem archCenterCompensation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T Z : E) (ξ center : ℂ) :
    center • T - ξ • T + ξ • Z - center • Z =
      (ξ - center) • (Z - T) := by
  rw [sub_smul, smul_sub, smul_sub]
  abel

theorem archCenterCompensatedBound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T Z : E) (ξ center : ℂ) (weight err : ℝ)
    (hξ : ‖ξ - center‖ ≤ weight) (hT : ‖T - Z‖ ≤ err) :
    ‖center • T - ξ • T + ξ • Z - center • Z‖ ≤ weight * err := by
  rw [archCenterCompensation, norm_smul, norm_sub_rev Z T]
  exact mul_le_mul hξ hT (norm_nonneg _) ((norm_nonneg _).trans hξ)

end Q484.U23
