import JPGeoTranslate
namespace Q484.Main
variable {L ι : Type*} [NormedField L] [IsUltrametricDist L]

theorem graph_sum_bound
    (s : Finset ι) (a x : ι → L) {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ C) (hx : ∀ i ∈ s, ‖x i‖ ≤ δ) :
    ‖∑ i ∈ s, a i * x i‖ ≤ C * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg hC hδ
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hu (u v : L) : ‖u + v‖ ≤ max ‖u‖ ‖v‖ := by
      simpa only [dist_zero_right, dist_eq_norm, add_sub_cancel_right, sub_zero]
        using IsUltrametricDist.dist_triangle_max (u + v) v 0
    apply le_trans (hu _ _)
    apply max_le
    · rw [norm_mul]
      exact mul_le_mul (ha i (by simp)) (hx i (by simp)) (norm_nonneg _) hC
    · exact ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
        (fun k hk => hx k (Finset.mem_insert_of_mem hk))

theorem graph_transfer_lower {I : Type*}
    (s : Finset ι) (a y y₀ : ι → L) (x z : I → L) (i j : I) {C δ c : ℝ}
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hlt : C * δ < c)
    (ha : ∀ k ∈ s, ‖a k‖ ≤ C) (hy : ∀ k ∈ s, ‖y k - y₀ k‖ ≤ δ)
    (hi : c ≤ ‖x i‖) (hj : ‖z j‖ = 1) (hx : ‖x j‖ ≤ 1)
    (graph : x i * z j - x j * z i = ∑ k ∈ s, a k * (y k - y₀ k)) :
    c ≤ ‖z i‖ ∧ z i ≠ 0 := by
  apply JPGeoTranslate x z i j ((mul_nonneg hC hδ).trans_lt hlt) hi hj hx
  rw [graph]
  exact (graph_sum_bound s a (fun k => y k - y₀ k) hC hδ ha hy).trans_lt hlt
#print axioms graph_transfer_lower
end Q484.Main
