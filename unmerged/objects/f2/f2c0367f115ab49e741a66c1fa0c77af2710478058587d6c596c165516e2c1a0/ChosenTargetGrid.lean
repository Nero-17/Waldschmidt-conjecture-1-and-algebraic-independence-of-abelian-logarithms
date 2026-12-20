import Q484.HeightFull.ChosenGridTrace

namespace Q484.HeightGrid
open Q484.Tensor Q484.Criterion Q484.Smooth Q484.Spectral Q484.Upper Q484.MovingCompare
variable {H m N s : ℕ}
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [NumberField F]

theorem chosenTargetGrid {d u q : ℕ} {W R D : ℝ} (t : ℕ)
    (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F)
    (τ : F →ₐ[ℚ] ℂ) (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (grid : GridInput τ (sliceK ops word out input ∘ gridIndex w e) u (W*R))
    (hu : 2 ≤ u) (ht : t = u^100)
    (hc₀ : (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) ≤ (2:ℝ)^D)
    (hq : D + W*R*t + (u:ℝ)^399 + 1 ≤ q) {c : F} (hc : c ≠ 0) :
    let A := c • sliceMatrix ops word out input
    let Z := fun x : SlicePaths H m N s t => (c ^ t)⁻¹ * pathTensor A x.1 x.2
    0 < Fintype.card (sliceData H m N s) ∧
    ‖traceVector (stationTarget H m N s t) - traceVector (fun j => (τ (Z j)).re)‖ ≤
      (t : ℝ) * ((2 : ℝ)^((u : ℝ)+1))^(t-1) * (2 : ℝ)^((u : ℝ)-(u : ℝ)^400) ∧
    (∀ σ, ‖embeddedArray Z σ‖ ≤ ((2 : ℝ)^(W*R))^t) ∧
    (t : ℝ) * ((2 : ℝ)^((u : ℝ)+1))^(t-1) * (2 : ℝ)^((u : ℝ)-(u : ℝ)^400) +
      Fintype.card (F →ₐ[ℚ] ℂ) * (2:ℝ)^(-(q:ℤ)) * ((2:ℝ)^(W*R))^t ≤ (2:ℝ)^(-((u:ℝ)^399)) := by
  obtain ⟨hwidth,hreal,hsz⟩ := stationTarget_grid t ops out input τ w e grid (by omega) hc
  exact ⟨hwidth,hreal,hsz,(chosen_grid_trace_error hu ht hc₀ hq).2.2⟩

#print axioms chosenTargetGrid
end Q484.HeightGrid
