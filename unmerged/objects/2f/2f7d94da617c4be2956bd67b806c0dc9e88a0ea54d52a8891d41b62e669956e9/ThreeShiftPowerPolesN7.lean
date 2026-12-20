import Mathlib
namespace Q484.MixedSlots
open Filter Topology
theorem chart_power_polesN7 (n : ℕ) (K D : Set ℂ) (hK : IsCompact K) (f : ℂ → ℂ)
    (reg : ∀ p ∈ K, p ∉ D → ContinuousAt f p)
    (pole : ∀ p ∈ K, p ∈ D → ∃ g : ℂ → ℂ, ContinuousAt g p ∧
      ∀ᶠ z in 𝓝 p, z ≠ p → (z-p)^n*f z = g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ D, ε ≤ ‖z-p‖) → ‖f z‖ ≤ C / ε^n := by
  classical
  have localBound : ∀ p ∈ K, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in 𝓝 p,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε^n ≤ c := by
    intro p hp
    by_cases hd : p ∈ D
    · obtain ⟨g,hg,he⟩ := pole p hp hd
      refine ⟨‖g p‖ + 1, by positivity, ?_⟩
      filter_upwards [he, hg.norm.eventually (gt_mem_nhds (lt_add_one ‖g p‖))] with z hz hb
      intro ε hε _ ha
      have hn : z ≠ p := sub_ne_zero.mp (norm_pos_iff.mp (hε.trans_le (ha p hd)))
      calc
        _ ≤ ‖f z‖ * ‖z-p‖^n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (ha p hd) n) (norm_nonneg _)
        _ = ‖g z‖ := by rw [← hz hn, norm_mul, norm_pow, mul_comm]
        _ ≤ _ := le_of_lt hb
    · refine ⟨‖f p‖ + 1, by positivity, ?_⟩
      filter_upwards [(reg p hp hd).norm.eventually (gt_mem_nhds (lt_add_one ‖f p‖))] with z hz
      intro ε hpos hε _
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) hε)).trans (le_of_lt hz)
  choose c hc hl using localBound
  let U (p : ℂ) (hp : p ∈ K) := {z : ℂ | ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ a ∈ D, ε ≤ ‖z-a‖) → ‖f z‖ * ε^n ≤ c p hp}
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun p : K => interior (U p.val p.property)) (fun _ => isOpen_interior)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z,hz⟩, mem_interior_iff_mem_nhds.mpr (hl z hz)⟩)
  refine ⟨∑ p ∈ s, c p.val p.property, Finset.sum_nonneg (fun p _ => hc _ _), ?_⟩
  intro z hz ε hε he ha
  obtain ⟨p,hp,hz'⟩ := Set.mem_iUnion₂.mp (hs hz)
  have hmem : z ∈ U p.val p.property := interior_subset hz'
  exact (le_div_iff₀ (pow_pos hε n)).mpr ((hmem ε hε he ha).trans
    (Finset.single_le_sum (f := fun p : K => c p.val p.property) (fun p _ => hc _ _) hp))

#print axioms chart_power_polesN7
end Q484.MixedSlots
