import Q484.ChartFull.Frequency
import Q484.Readout.FibreMass

namespace Q484.ChartPhysical
open Q484.Readout Q484.ChartFull

theorem mixedSourceFrequency {V : Type} [AddCommGroup V] [Module ℂ V] {n d : ℕ}
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))
    (u : (Fin d → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (dim : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (m : ℕ) (freq : Option (Fin dim) → Fin n → ℤ),
      (∀ a i, ‖(freq a i : ℂ)‖ ≤ (m : ℝ)) →
      let H := fun a => frequencyForm period t (freq a)
      (∑ a, ∑ k, ‖(H a).comp ((period.trans t).toLinearMap.comp u) (Pi.single k 1)‖) ≤ G * m := by
  let B := ∑ _a : Option (Fin dim), ∑ k : Fin d, ‖(2 * Real.pi * Complex.I : ℂ)‖ *
    ∑ i, ‖u (Pi.single k 1) i‖
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro m freq hf H
  exact (fibreLinear_mass period t u H freq (fun a => frequency_form period t (freq a)) hf).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 B) (Nat.cast_nonneg m))

#print axioms mixedSourceFrequency
end Q484.ChartPhysical
