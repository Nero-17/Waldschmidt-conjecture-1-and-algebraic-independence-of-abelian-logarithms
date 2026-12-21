import Q484.MixedSlots.ThreeShiftTensorN6
namespace Q484.MixedSlots
open Filter Finset
open scoped Classical
theorem threeShiftInverseBoundsN6 {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ)
    (hS : S.det ≠ 0) :
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (B : ℝ),
      V * S.transpose = 1 ∧ 1 ≤ B ∧
      (∀ i j, ‖S.transpose i j‖ ≤ B) ∧ (∀ i j, ‖V i j‖ ≤ B) ∧
      ∀ (m : ℕ → ℕ), Tendsto m atTop atTop →
      ∀ (b A : ℝ) (power : ℕ), 0 < A → 0 < power →
      ∀ᶠ r in atTop, B ≤ (m r : ℝ)^A ∧ b ≤ (m r : ℝ)^A ∧
        B ≤ (m r : ℝ)^power ∧ b ≤ (m r : ℝ)^power := by
  let V := (S.transpose)⁻¹
  have hV : V * S.transpose = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hS))
  let f := fun p : Fin d × Fin d => ‖S.transpose p.1 p.2‖ + ‖V p.1 p.2‖
  let B := max 1 (∑ p, f p)
  have bound (i j) : f (i,j) ≤ B :=
    (Finset.single_le_sum (f := f) (fun p _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.mem_univ (i,j))).trans (le_max_right _ _)
  refine ⟨V,B,hV,le_max_left _ _,fun i j => (le_add_of_nonneg_right (norm_nonneg _)).trans
    (bound i j),fun i j => (le_add_of_nonneg_left (norm_nonneg _)).trans (bound i j),?_⟩
  intro m hm b A power hA hpower
  have top : Tendsto (fun r => (m r : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h₁ := ((tendsto_rpow_atTop hA).comp top).eventually (eventually_ge_atTop (max B b))
  have h₂ := ((tendsto_rpow_atTop (by exact_mod_cast hpower : 0 < (power : ℝ))).comp top).eventually
    (eventually_ge_atTop (max B b))
  filter_upwards [h₁,h₂] with r hr hr'
  change max B b ≤ (m r : ℝ) ^ (power : ℝ) at hr'
  rw [Real.rpow_natCast] at hr'
  exact ⟨(le_max_left _ _).trans hr,(le_max_right _ _).trans hr,
    (le_max_left _ _).trans hr',(le_max_right _ _).trans hr'⟩

#print axioms threeShiftInverseBoundsN6
end Q484.MixedSlots
