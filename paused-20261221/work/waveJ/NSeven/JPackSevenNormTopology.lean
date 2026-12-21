import JPackSevenNormValuation
open scoped NNReal
open Filter Topology
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L)

theorem n7_norm_nhds (s : Set M) :
    s ∈ 𝓝 (0 : M) ↔ ∃ γ : (ℝ≥0)ˣ, {a : M | n7_norm_valuation M a < (γ : ℝ≥0)} ⊆ s := by
  constructor
  · intro hs
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
    let a : ℝ≥0 := ⟨ε,hε.le⟩
    have ha : a ≠ 0 := ne_of_gt (show 0 < a from hε)
    refine ⟨Units.mk0 a ha, ?_⟩
    intro x hx
    apply he
    rw [Metric.mem_ball,dist_zero_right]
    exact hx
  · rintro ⟨γ,hγ⟩
    have hp : 0 < (γ : ℝ≥0) := pos_of_ne_zero γ.ne_zero
    refine Metric.mem_nhds_iff.mpr ⟨((γ : ℝ≥0) : ℝ),hp,?_⟩
    intro x hx
    apply hγ
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact hx

theorem n7_nontrivial_valuation : (n7_norm_valuation M).IsNontrivial := by
  obtain ⟨a,ha⟩ := n7_valuation_large M
  have hva : n7_norm_valuation M a ≠ 0 := ne_of_gt (zero_lt_one.trans ha)
  have ha0 : a ≠ 0 := fun h => hva (by rw [h,map_zero])
  constructor
  first
  | exact ⟨a,ha⟩
  | exact ⟨a,ha0,ne_of_gt ha⟩
  | exact ⟨a,hva,ne_of_gt ha⟩
  | exact ⟨a,ne_of_gt (zero_lt_one.trans ha),ne_of_gt ha⟩

end Q484.PackSeven
