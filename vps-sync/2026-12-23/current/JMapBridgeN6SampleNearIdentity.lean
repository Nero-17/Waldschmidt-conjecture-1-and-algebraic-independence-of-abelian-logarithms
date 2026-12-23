import Mathlib

namespace Q484.PackSeven
open Matrix

/- N6Kodaira: supply det in n6MomentCellJet by taking M to be
   Matrix.of (fun i j : Fin k => sample (ιU (lifts j)) i) at the
   original scale. Discharge rows by the actual sampling error estimates
   for these lifts, retaining growth, reps and all geometric inputs.
   Recheck the call when the sampling estimates are available. -/
theorem n6SampleNearIdentity {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (rows : ∀ i, (∑ j, |M i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j|) < 1) :
    IsUnit M.det := by
  apply isUnit_iff_ne_zero.mpr
  intro hz
  obtain ⟨v,hv,hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨k,hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
    ⟨k, Finset.mem_univ k⟩
  have hi : 0 < |v i| := (abs_pos.mpr hk).trans_le (hmax k (Finset.mem_univ k))
  let R := M - 1
  have eq : R *ᵥ v = -v := by
    unfold R
    rw [Matrix.sub_mulVec, hMv, Matrix.one_mulVec, zero_sub]
  have row : (∑ j, |R i j|) < 1 := rows i
  apply (lt_irrefl |v i|)
  calc
    |v i| = |(R *ᵥ v) i| := by rw [eq, Pi.neg_apply, abs_neg]
    _ ≤ ∑ j, |R i j * v j| := by
      change |∑ j, R i j * v j| ≤ ∑ j, |R i j * v j|
      exact Finset.abs_sum_le_sum_abs (fun j : Fin m => R i j * v j) Finset.univ
    _ ≤ ∑ j, |R i j| * |v i| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmax j hj) (abs_nonneg _)
    _ = (∑ j, |R i j|) * |v i| := (Finset.sum_mul _ _ _).symm
    _ < 1 * |v i| := mul_lt_mul_of_pos_right row hi
    _ = |v i| := one_mul _

#print axioms n6SampleNearIdentity
end Q484.PackSeven
