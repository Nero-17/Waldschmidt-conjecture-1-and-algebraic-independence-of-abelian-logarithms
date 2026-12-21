import Q484.ExtensionsFull.CorrectionRankRows
import Q484.Smooth.IdealNorm
namespace Q484.MixedSlots
open Q484.Local Q484.Smooth
open scoped NumberField Classical
set_option maxHeartbeats 1500000

theorem threeShiftRowsN6 {F H Δ I : Type} [Field F] [NumberField F]
    [DecidableEq H] [DecidableEq Δ] {t : H → ℕ} {c n : ℕ}
    (idx : I ≃ Σ i, Fin (t i) × Δ)
    (rows : ∀ i, Matrix (Fin c) (Fin (t i)) F)
    (den : Ideal (𝓞 F)) (clear : ∀ i a b, IdealClears den (rows i a b))
    (width : ∀ i, t i ≤ n) (B : ℝ) (hb : 0 ≤ B)
    (arch : ∀ (τ : F →+* ℂ) i a b, ‖τ (rows i a b)‖ ≤ B) :
    let corr := sumGrid idx (fun i => reindexedCorrection (Equiv.refl _) (rows i))
    (∀ i j, IdealClears den (corr i j)) ∧
    ∀ (τ : F →+* ℂ) i j, ‖τ (corr i j)‖ ≤ 1+(c:ℝ)*(((n:ℝ)+1)^c*B) := by
  intro corr
  have zero : IdealClears den (0:F) := fun _ _ => ⟨0,by simp⟩
  constructor
  · apply sumGrid_entry idx _ (IdealClears den) zero
    intro g i j
    simp only [reindexedCorrection, Matrix.submatrix_apply, Equiv.refl_apply,
      Matrix.sub_apply, rowTensor, Matrix.of_apply]
    have h : IdealClears den (if i.2 = j.2 then
        (rowVandermonde (rowNode (s:=t g) F) c * rows g) i.1 j.1 else 0) := by
      split
      · rw [Matrix.mul_apply]
        apply IdealClears.sum
        intro a _
        intro x hx
        obtain ⟨y,hy⟩ := clear g a j.1 x hx
        refine ⟨((i.1.val:𝓞 F)+1)^a.val*y,?_⟩
        simp only [rowVandermonde, Matrix.of_apply, rowNode, map_mul, map_pow,
          map_add, map_natCast, map_one, ← hy]
        ring
      · exact zero
    intro x hx
    obtain ⟨y,hy⟩ := h x hx
    rw [mul_sub, hy, Matrix.one_apply]
    split
    · exact ⟨x-y, by simp⟩
    · exact ⟨-y, by simp⟩
  · intro τ
    apply sumGrid_entry idx _ (fun x => ‖τ x‖ ≤ 1+(c:ℝ)*(((n:ℝ)+1)^c*B))
      (by rw [map_zero,norm_zero]; positivity)
    intro g i j
    simp only [reindexedCorrection, Matrix.submatrix_apply, Equiv.refl_apply,
      Matrix.sub_apply, rowTensor, Matrix.of_apply, map_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Matrix.one_apply]
      split <;> simp
    split
    · rw [Matrix.mul_apply, map_sum]
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
        (g := fun _ => ((n:ℝ)+1)^c*B) ?_) ?_)
      · intro a _
        rw [map_mul, norm_mul]
        refine mul_le_mul ?_ (arch τ g a j.1) (norm_nonneg _) (by positivity)
        simp only [rowVandermonde, Matrix.of_apply, rowNode, map_pow, map_add,
          map_natCast, map_one, norm_pow]
        apply le_trans (pow_le_pow_left₀ (norm_nonneg _) _ a.val)
          (pow_le_pow_right₀ (show 1 ≤ (n:ℝ)+1 by simp) a.isLt.le)
        exact (norm_add_le _ _).trans (by
          rw [norm_one, Complex.norm_natCast]
          exact add_le_add_left (Nat.cast_le.mpr (i.1.isLt.le.trans (width g))) _)
      · simp
    · rw [map_zero,norm_zero]
      positivity

#print axioms threeShiftRowsN6
end Q484.MixedSlots
