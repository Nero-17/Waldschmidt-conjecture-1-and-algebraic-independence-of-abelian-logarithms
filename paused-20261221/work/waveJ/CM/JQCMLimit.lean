import JQCMFinite
open Filter Finset
open scoped Topology
namespace Q484.JointCrystal
variable {F : Type*} [NormedField F]

theorem cm_local_terms (a : ℕ → F) (x : F)
    (h : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 x)) :
    Tendsto a atTop (𝓝 0) := by
  have hnext := h.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, Finset.sum_range_succ,
    add_sub_cancel_left, sub_self] using hnext.sub h

theorem cm_triangle_limit (hu : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a b : ℕ → F) (x y : F)
    (ha : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 x))
    (hb : Tendsto (fun n => ∑ i ∈ range n, b i) atTop (𝓝 y)) :
    Tendsto (cm_triangle a b) atTop (𝓝 (x*y)) := by
  have h₁ := cm_local_terms a x ha
  have h₂ := cm_local_terms b y hb
  obtain ⟨M, hM, bound⟩ := cm_bounded_pair a b h₁ h₂
  have diff : Tendsto (fun n => (∑ i ∈ range n, a i) * (∑ j ∈ range n, b j)
      - cm_triangle a b n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hd := div_pos (half_pos hε) hM
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((h₁.eventually (Metric.ball_mem_nhds 0 hd)).and
        (h₂.eventually (Metric.ball_mem_nhds 0 hd)))
    have tail : ∀ i ≥ N, ‖a i‖ ≤ ε/2/M ∧ ‖b i‖ ≤ ε/2/M := by
      intro i hi
      have h := hN i hi
      simp only [Metric.mem_ball, dist_zero_right] at h
      exact ⟨h.1.le, h.2.le⟩
    filter_upwards [eventually_ge_atTop (2*N)] with n hn
    rw [dist_zero_right]
    have h := cm_triangle_bound hu a b M (ε/2/M) N bound tail n hn
    rw [div_mul_cancel₀ _ hM.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  simpa only [Pi.mul_apply, Pi.sub_apply, sub_sub_cancel, sub_zero]
    using (ha.mul hb).sub diff

theorem cm_triangle_cross (hu : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a b c d : ℕ → F) (x y z w : F)
    (ha : Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 x))
    (hb : Tendsto (fun n => ∑ i ∈ range n, b i) atTop (𝓝 y))
    (hc : Tendsto (fun n => ∑ i ∈ range n, c i) atTop (𝓝 z))
    (hd : Tendsto (fun n => ∑ i ∈ range n, d i) atTop (𝓝 w))
    (cross : cm_triangle a b = cm_triangle c d) : x*y = z*w := by
  have h := cm_triangle_limit hu a b x y ha hb
  rw [cross] at h
  exact tendsto_nhds_unique h (cm_triangle_limit hu c d z w hc hd)

end Q484.JointCrystal
