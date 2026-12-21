import JXTorLocal

open MeasureTheory
namespace Q484.Local

theorem fwCompactFrameLower {X : Type} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (w : X → ℝ)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ w x := by
  by_cases h : K.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn h hw
    exact ⟨w x, hp x hx, fun _ hy => hmin hy⟩
  · exact ⟨1, one_pos, fun x hx => (h ⟨x, hx⟩).elim⟩

theorem fwCompactFrameSublevel {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (mass : Measure X) {K : Set X} (hK : IsCompact K) (w : X → ℝ)
    (hw : ContinuousOn w K) (hp : ∀ x ∈ K, 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : X → ℂ) (sNorm : X → ℝ),
      (∀ x ∈ K, sNorm x = ‖f x‖ * w x) → ∀ t : ℝ,
      mass {x | x ∈ K ∧ sNorm x ≤ t} ≤ mass {x | x ∈ K ∧ ‖f x‖ ≤ t / c} := by
  obtain ⟨c, hc, hmin⟩ := fwCompactFrameLower hK w hw hp
  refine ⟨c, hc, ?_⟩
  intro f sNorm heq t
  apply fwFrameSublevel mass K f sNorm hc t
  intro x hx
  rw [heq x hx, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hmin x hx) (norm_nonneg _)

end Q484.Local
