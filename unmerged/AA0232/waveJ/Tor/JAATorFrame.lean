import JZTorFrame

open MeasureTheory
namespace Q484.Local

theorem fwUnitFrameSublevel {X E : Type} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (mass : Measure X) {K : Set X} (hK : IsCompact K)
    (u : X → ℂ) (e : X → E) (hu : ContinuousOn u K) (he : ContinuousOn e K)
    (hu0 : ∀ x ∈ K, u x ≠ 0) (he0 : ∀ x ∈ K, e x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : X → ℂ) (s : X → E),
      (∀ x ∈ K, s x = (u x * p x) • e x) → ∀ t : ℝ,
      mass {x | x ∈ K ∧ ‖s x‖ ≤ t} ≤ mass {x | x ∈ K ∧ ‖p x‖ ≤ t / c} := by
  obtain ⟨c, hc, hbound⟩ := fwCompactFrameSublevel mass hK
    (fun x => ‖u x‖ * ‖e x‖) (hu.norm.mul he.norm)
    (fun x hx => mul_pos (norm_pos_iff.mpr (hu0 x hx)) (norm_pos_iff.mpr (he0 x hx)))
  refine ⟨c, hc, ?_⟩
  intro p s hs
  apply hbound p (fun x => ‖s x‖)
  intro x hx
  rw [hs x hx, norm_smul, norm_mul, mul_comm ‖u x‖, mul_assoc]

end Q484.Local
