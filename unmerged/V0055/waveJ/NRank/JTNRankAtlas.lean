import JTNRankQuot
namespace Q484.AddChange
theorem finiteAtlasUniform {ι : Type*} [Fintype ι] [Nonempty ι] (r L : ι → ℝ) (hr : ∀ i, 0 < r i) (hL : ∀ i, 0 ≤ L i) : ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ i, ρ ≤ r i ∧ L i ≤ K := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
  exact ⟨r i, L j + 1, hr i, by linarith [hL j], fun k => ⟨hi k (Finset.mem_univ k), by linarith [hj k (Finset.mem_univ k)]⟩⟩
theorem atlasFrame {X : Type*} [PseudoMetricSpace X] (w : X → ℝ) (x y : X) (M : ℕ) (hM : 0 < M) (L K c : ℝ) (hK : 0 ≤ K) (hLK : L ≤ K)
    (hx : 0 < w x) (hy : 0 < w y)
    (hlip : |Real.log (w x) - Real.log (w y)| ≤ L * dist x y)
    (hr : dist x y ≤ c / (M : ℝ)) :
    w x ^ M ≤ Real.exp (K * c) * w y ^ M ∧
    w y ^ M ≤ Real.exp (K * c) * w x ^ M :=
  frame_power_comparison w x y M hM K c hK hx hy
    (hlip.trans (mul_le_mul_of_nonneg_right hLK dist_nonneg)) hr
end Q484.AddChange
