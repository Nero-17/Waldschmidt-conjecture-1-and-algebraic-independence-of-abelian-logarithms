import Q484.SignedFull.DirectFinalJetManyContract
import Q484.SignedFull.DirectFinalJetFrame

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Tensor Q484.Readout Matrix
variable {I J S K : Type} [NormedField K] [IsUltrametricDist K]
    [Fintype I] [Fintype J] [DecidableEq (Col I J)] {D : ℕ}

theorem finalSourceVector_bound (n₀ : ℕ) (marks : MarkIndex I J → K)
    (z : I ⊕ Fin 2) (j : Col I J) :
    ‖finalSourceVector n₀ marks z j‖ ≤ max 1 ‖marks‖ := by
  have h (b : Col I J) : ‖(Pi.single j 1 : Col I J → K) b‖ ≤ 1 := by
    by_cases e : b = j <;> simp [Pi.single_apply,e]
  apply (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left ..))).mpr
  intro a
  rcases z with i | b
  · simp only [finalSourceVector, Sum.elim_inl, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((h _).trans (le_max_left ..)) ?_)
    rw [norm_neg, norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one K _) (norm_nonneg _) (h _))).trans
      ((norm_le_pi_norm marks _).trans (le_max_right ..))
  · exact (h (.moving a b)).trans (le_max_left ..)

theorem finalJetManyBound (node : ManyNode S D) (s : S) (n₀ : ℕ)
    (marks : MarkIndex I J → K) (z : I ⊕ Fin 2) (j : Col I J) :
    ‖manyNodeMatrix K node s *ᵥ finalSourceVector n₀ marks z j‖ ≤ max 1 ‖marks‖ :=
  (manyNodeMatrix_contract node s _).trans (finalSourceVector_bound n₀ marks z j)

theorem finalJetManyBound_entry (node : ManyNode S D) (s : S) (n₀ : ℕ)
    (marks : MarkIndex I J → K) (z : I ⊕ Fin 2) (j : Col I J) (a : Fin 2) :
    ‖(manyNodeMatrix K node s *ᵥ finalSourceVector n₀ marks z j) a‖ ≤ max 1 ‖marks‖ :=
  (norm_le_pi_norm _ a).trans (finalJetManyBound node s n₀ marks z j)

#print axioms finalJetManyBound_entry
end Q484.Signed.Direct
