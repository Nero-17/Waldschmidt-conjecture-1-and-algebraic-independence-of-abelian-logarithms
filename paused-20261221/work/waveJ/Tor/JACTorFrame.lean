import JXTorLocal

open MeasureTheory
namespace Q484.Local

theorem fwLocalFrameNeighborhood {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] (e : X → E) {x : X}
    (he : ContinuousAt e x) (hx : e x ≠ 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖e x‖ / 2 ≤ ‖e y‖ := by
  have h : ‖e x‖ / 2 < ‖e x‖ := half_lt_self (norm_pos_iff.mpr hx)
  have hmem : {y | ‖e x‖ / 2 < ‖e y‖} ∈ nhds x :=
    he.norm.preimage_mem_nhds (Ioi_mem_nhds h)
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp hmem
  exact ⟨U, ho, hxU, fun y hy => le_of_lt (hU hy)⟩

theorem fwLocalFrameGridThreshold {X E : Type} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (mass : Measure X)
    (e : X → E) {x : X} (he : ContinuousAt e x) (hx : e x ≠ 0) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ (f : X → ℂ) (s : X → E),
      (∀ y ∈ U, s y = f y • e y) → ∀ N : ℕ,
      mass {y | y ∈ U ∧ ‖s y‖ ≤ 1 / (N : ℝ)} ≤
        mass {y | y ∈ U ∧ ‖f y‖ ≤ 1 / (N : ℝ) / (‖e x‖ / 2)} := by
  obtain ⟨U, ho, hxU, hb⟩ := fwLocalFrameNeighborhood e he hx
  refine ⟨U, ho, hxU, ?_⟩
  intro f s hs N
  refine fwFrameSublevel mass U f (fun y => ‖s y‖)
    (half_pos (norm_pos_iff.mpr hx)) (1 / (N : ℝ)) ?_
  intro y hy
  rw [hs y hy, norm_smul, mul_comm (‖e x‖ / 2)]
  exact mul_le_mul_of_nonneg_left (hb y hy) (norm_nonneg _)

end Q484.Local
