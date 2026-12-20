import Q484.CompareFull.ExpandAlphabet
namespace Q484.MovingCompare
open Matrix Q484.CompareFull

theorem pairDirectionDiffN6 {k d m : ℕ}
    (U : Fin k → Matrix (Fin d) (Fin d) ℂ) (r s : Fin k)
    (u : BoundedFrequency d m) {δ : ℝ}
    (h : ∀ i j, ‖U r i j - U s i j‖ ≤ δ) (i : Fin d) :
    ‖(U r *ᵥ (fun j => -(u.val j : ℂ))) i -
      (U s *ᵥ (fun j => -(u.val j : ℂ))) i‖ ≤ (d:ℝ)*δ*m := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, δ * (m:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_neg]
      have hu : ‖(u.val j : ℂ)‖ ≤ (m:ℝ) := by
        simpa using (show ((u.val j).natAbs : ℝ) ≤ (m:ℝ) by exact_mod_cast u.property j)
      exact mul_le_mul (h i j) hu (norm_nonneg _) ((norm_nonneg _).trans (h i j))
    _ = _ := by simp [mul_assoc]

#print axioms pairDirectionDiffN6
end Q484.MovingCompare

