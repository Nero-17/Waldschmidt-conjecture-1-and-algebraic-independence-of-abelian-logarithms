import JPackSevenNormTopology
import JPackSevenIntegerCompact
import Mathlib.Topology.Algebra.Valued.LocallyCompact
open scoped NNReal
open Valued
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L)

theorem n7_small_radius (ε : ℝ) (hε : 0 < ε) : ∃ a : M, a ≠ 0 ∧ ‖a‖ < ε := by
  obtain ⟨x,hx⟩ := n7_valuation_large M
  change 1 < ‖x‖ at hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hs : ‖x⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hs
  exact ⟨x⁻¹ ^ n,pow_ne_zero _ (inv_ne_zero hx0),by rw [norm_pow]; exact hn⟩

def n7_norm_valued : Valued M ℝ≥0 where
  v := n7_norm_valuation M
  is_topological_valuation := by
    intro s
    let w := n7_norm_valuation M
    constructor
    · intro hs
      obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hs
      obtain ⟨a,ha,haε⟩ := n7_small_radius M ε hε
      refine ⟨Units.mk0 (w.restrict a) ((map_ne_zero w.restrict).mpr ha), ?_⟩
      intro x hx
      apply he
      rw [Metric.mem_ball,dist_zero_right]
      change w.restrict x < w.restrict a at hx
      have hxa : w x < w a := (w.restrict_lt_iff).mp hx
      exact lt_trans (show ‖x‖ < ‖a‖ from hxa) haε
    · rintro ⟨γ,hγ⟩
      obtain ⟨δ,hδ⟩ : ∃ δ : ℝ≥0, ∀ x : M, w.restrict x < γ.val ↔ w x < δ := by
        exact ⟨_,fun _ => w.restrict_lt_iff_lt_embedding⟩
      have hp : 0 < δ := by
        have ht := (hδ 0).mp (by rw [map_zero]; exact pos_of_ne_zero γ.ne_zero)
        rwa [map_zero] at ht
      refine Metric.mem_nhds_iff.mpr ⟨(δ : ℝ),hp,?_⟩
      intro x hx
      apply hγ
      rw [Metric.mem_ball,dist_zero_right] at hx
      exact (hδ x).mpr hx

theorem n7_integer_dvr [FiniteDimensional ℚ_[p] M] :
    IsDiscreteValuationRing (n7_integer_ring M) := by
  letI : Valued M ℝ≥0 := n7_norm_valued M
  letI : (Valued.v : Valuation M ℝ≥0).IsNontrivial := n7_nontrivial_valuation M
  letI : CompactSpace (Valued.v : Valuation M ℝ≥0).valuationSubring :=
    n7_integer_compact_space M
  exact Valued.integer.isDiscreteValuationRing_of_compactSpace (K := M) (Γ₀ := ℝ≥0)

end
end Q484.PackSeven
