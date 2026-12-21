import JPGeoGraphBound
namespace Q484.Main
theorem graph_transfer_uniform {L ι I : Type*} [NormedField L]
    [IsUltrametricDist L] {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ C * δ < c ∧
      ∀ (s : Finset ι) (a y y₀ : ι → L) (x z : I → L) (i j : I),
        (∀ k ∈ s, ‖a k‖ ≤ C) →
        (∀ k ∈ s, ‖y k - y₀ k‖ ≤ δ) →
        c ≤ ‖x i‖ → ‖z j‖ = 1 → ‖x j‖ ≤ 1 →
        x i * z j - x j * z i = ∑ k ∈ s, a k * (y k - y₀ k) →
        c ≤ ‖z i‖ ∧ z i ≠ 0 := by
  let δ := min 1 (c / (C + 1))
  have hp : 0 < C + 1 := by linarith
  have hδ : 0 < δ := lt_min one_pos (div_pos hc hp)
  have hbound : δ * (C + 1) ≤ c := (le_div_iff₀ hp).mp (min_le_right _ _)
  have hlt : C * δ < c := by nlinarith
  refine ⟨δ, hδ, min_le_left _ _, hlt, ?_⟩
  intro s a y y₀ x z i j ha hy hi hj hx graph
  exact graph_transfer_lower s a y y₀ x z i j hC hδ.le hlt ha hy hi hj hx graph
end Q484.Main
