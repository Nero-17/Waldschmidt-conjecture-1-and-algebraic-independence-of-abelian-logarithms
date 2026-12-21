import Q484.HeightFull.RankStopSampleMatrix

namespace Q484.Height.ComplexFactor

theorem chosenActualInverse {d k m : ℕ}
    (M₀ V : Matrix (Fin d) (Fin d) ℂ) (hV : V * M₀ = 1)
    (hm : 1 ≤ (m : ℝ)) (hM : ∀ i j, ‖M₀ i j‖ ≤ (m : ℝ))
    (hD : ∀ i j, ‖V i j‖ ≤ (m : ℝ)) :
    let U₀ := fun _ : Fin k => M₀
    ∃ D₁ : Fin k → Matrix (Fin d) (Fin d) ℂ, (∀ a, D₁ a * U₀ a = 1) ∧
      ∃ B₁ : ℝ, 1 ≤ B₁ ∧ (∀ a i j, ‖U₀ a i j‖ ≤ B₁) ∧
        (∀ a i j, ‖D₁ a i j‖ ≤ B₁) ∧ B₁ ≤ (m : ℝ) ^ (1 : ℝ) := by
  exact ⟨fun _ => V, fun _ => hV, (m : ℝ), hm, fun _ => hM, fun _ => hD,
    (Real.rpow_one (m : ℝ)).symm.le⟩

#print axioms chosenActualInverse
end Q484.Height.ComplexFactor
