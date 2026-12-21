import JZTorFrame

open MeasureTheory
namespace Q484.Local

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]

theorem fwLineChartSublevel (mass : Measure X) {K : Set X} (hK : IsCompact K)
    (chart : ∀ x, ℂ ≃ₗ[ℂ] E x)
    (he : ContinuousOn (fun x => ‖chart x 1‖) K)
    (u : X → ℂ) (hu : ContinuousOn u K) (hu0 : ∀ x ∈ K, u x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : ∀ x, E x) (p : X → ℂ),
      (∀ x ∈ K, (chart x).symm (s x) = u x * p x) → ∀ t : ℝ,
      mass {x | x ∈ K ∧ ‖s x‖ ≤ t} ≤ mass {x | x ∈ K ∧ ‖p x‖ ≤ t / c} := by
  have hn : ∀ x, chart x 1 ≠ 0 := by
    intro x h
    exact one_ne_zero ((chart x).injective (h.trans (map_zero (chart x)).symm))
  obtain ⟨c, hc, hbound⟩ := fwCompactFrameSublevel mass hK
    (fun x => ‖u x‖ * ‖chart x 1‖) (hu.norm.mul he)
    (fun x hx => mul_pos (norm_pos_iff.mpr (hu0 x hx)) (norm_pos_iff.mpr (hn x)))
  refine ⟨c, hc, ?_⟩
  intro s p hs
  refine hbound p (fun x => ‖s x‖) ?_
  intro x hx
  have h : s x = (u x * p x) • chart x 1 := by
    rw [← map_smul, smul_eq_mul, mul_one, ← hs x hx, LinearEquiv.apply_symm_apply]
  rw [h, norm_smul, norm_mul, mul_comm ‖u x‖, mul_assoc]

theorem fwLineChartThreshold (mass : Measure X) {K : Set X} (hK : IsCompact K)
    (chart : ∀ x, ℂ ≃ₗ[ℂ] E x)
    (he : ContinuousOn (fun x => ‖chart x 1‖) K)
    (u : X → ℂ) (hu : ContinuousOn u K) (hu0 : ∀ x ∈ K, u x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : ∀ x, E x) (p : X → ℂ),
      (∀ x ∈ K, (chart x).symm (s x) = u x * p x) → ∀ N : ℕ,
      mass {x | x ∈ K ∧ ‖s x‖ ≤ 1 / (N : ℝ)} ≤
        mass {x | x ∈ K ∧ ‖p x‖ ≤ 1 / ((N : ℝ) * c)} := by
  obtain ⟨c, hc, h⟩ := fwLineChartSublevel mass hK chart he u hu hu0
  refine ⟨c, hc, ?_⟩
  intro s p hs N
  rw [show (1 : ℝ) / ((N : ℝ) * c) = 1 / (N : ℝ) / c by simp [div_eq_mul_inv, mul_comm]]
  exact h s p hs (1 / (N : ℝ))

end Q484.Local

