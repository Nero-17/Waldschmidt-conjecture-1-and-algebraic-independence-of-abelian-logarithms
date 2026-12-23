import Mathlib
namespace Q484.Quant

theorem n15Interp {V J : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (W : Submodule ℂ V) (Φ : V →L[ℂ] ℂ) (u : V) (hu : u ∈ W)
    (x y : J → V) (hx : ∀ j, Φ (x j) = 0) (hy : ∀ j, y j ∈ W)
    (δ : ℝ) (hd : 0 < δ) (hl : δ ≤ ‖Φ u‖)
    (ε : J → ℝ) (he : ∀ j, ‖y j - x j‖ ≤ ε j) :
    ∃ z : J → V, ∀ j, z j ∈ W ⊓ LinearMap.ker Φ.toLinearMap ∧
      ‖z j - x j‖ ≤ ε j + ((‖Φ‖ * ε j) / δ) * ‖u‖ := by
  have hn := norm_pos_iff.mp (hd.trans_le hl)
  refine ⟨fun j => y j - (Φ (y j) / Φ u) • u,?_⟩
  intro j
  constructor
  · refine ⟨W.sub_mem (hy j) (W.smul_mem _ hu),?_⟩
    change Φ (y j - (Φ (y j) / Φ u) • u) = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  · have h : ‖Φ (y j)‖ ≤ ‖Φ‖ * ε j := by
      have b := (Φ.le_opNorm (y j - x j)).trans
        (mul_le_mul_of_nonneg_left (he j) (norm_nonneg _))
      rwa [map_sub,hx,sub_zero] at b
    rw [sub_right_comm]
    refine (norm_sub_le _ _).trans (add_le_add (he j) ?_)
    rw [norm_smul,norm_div]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right h (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left ((norm_nonneg _).trans h) hd hl)) (norm_nonneg _)
end Q484.Quant
