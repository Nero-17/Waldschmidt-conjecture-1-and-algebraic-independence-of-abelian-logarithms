import JPackSevenUltra
open Filter Topology
namespace Q484.PackSeven

theorem truncation_precision {K : Type*} [NormedField K] [IsUltrametricDist K]
    (B ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ A S : K, ‖A - S‖ ≤ B * (1 / 2 : ℝ) ^ J →
      ‖A - S‖ < ε ∧ (ε ≤ ‖A‖ → ‖S‖ = ‖A‖ ∧ S ≠ 0) := by
  have ht : Tendsto (fun J : ℕ => B * (1 / 2 : ℝ) ^ J) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul B
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨J₀, ?_⟩
  intro J hJ A S htail
  have he : ‖A - S‖ < ε := htail.trans_lt (hJ₀ J hJ)
  refine ⟨he, ?_⟩
  intro hA
  have hsmall : ‖A - S‖ < ‖A‖ := he.trans_le hA
  have hmax (a b : K) : ‖a‖ ≤ max ‖a - b‖ ‖b‖ := by
    simpa only [sub_add_cancel] using IsUltrametricDist.norm_add_le_max (a - b) b
  have heq : ‖S‖ = ‖A‖ := by
    apply le_antisymm
    · refine (hmax S A).trans (max_le ?_ le_rfl)
      rw [norm_sub_rev]
      exact hsmall.le
    · exact (le_max_iff.mp (hmax A S)).resolve_left (not_le.mpr hsmall)
  exact ⟨heq, norm_pos_iff.mp (by rw [heq]; exact hε.trans_le hA)⟩

theorem ball_add {L : Type*} [NormedField L] [IsUltrametricDist L]
    {n : ℕ} {z w : Fin n → L} {r : ℝ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖z + w‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg z).trans hz)).mpr
  intro i
  exact (IsUltrametricDist.norm_add_le_max (z i) (w i)).trans
    (max_le ((norm_le_pi_norm z i).trans hz) ((norm_le_pi_norm w i).trans hw))

end Q484.PackSeven
