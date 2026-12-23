import Mathlib
namespace Q484.Quant

theorem n12_correct {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ) (x y z : E)
    (hx : Φ x = 0) (hy : y ∈ W) (hz : z ∈ W)
    {ε B c : ℝ} (hε : ‖x - y‖ ≤ ε) (hB : ‖z‖ ≤ B)
    (hc : 0 < c) (hφ : c ≤ ‖Φ z‖) :
    ∃ w ∈ (W ⊓ LinearMap.ker Φ.toLinearMap : Submodule ℂ E),
      ‖x - w‖ ≤ (1 + ‖Φ‖ * B / c) * ε := by
  have hp := hc.trans_le hφ
  have hn := norm_pos_iff.mp hp
  have hval : ‖Φ y‖ ≤ ‖Φ‖ * ε := by
    have h := (Φ.le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_left hε (norm_nonneg _))
    simpa only [map_sub,hx,zero_sub,norm_neg] using h
  refine ⟨y - (Φ y / Φ z) • z,⟨W.sub_mem hy (W.smul_mem _ hz),?_⟩,?_⟩
  · change Φ (y - (Φ y / Φ z) • z) = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  · rw [show x - (y - (Φ y / Φ z) • z) = x - y + (Φ y / Φ z) • z by abel]
    have hratio : ‖Φ y / Φ z‖ ≤ ‖Φ‖ * ε / c := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right hval hp.le).trans
        (div_le_div_of_nonneg_left ((norm_nonneg _).trans hval) hc hφ)
    calc
      _ ≤ ‖x-y‖ + ‖(Φ y / Φ z) • z‖ := norm_add_le _ _
      _ ≤ ε + (‖Φ‖ * ε / c) * B := by
        rw [norm_smul]
        exact add_le_add hε (mul_le_mul hratio hB (norm_nonneg _) ((norm_nonneg _).trans hratio))
      _ = _ := by ring
end Q484.Quant
