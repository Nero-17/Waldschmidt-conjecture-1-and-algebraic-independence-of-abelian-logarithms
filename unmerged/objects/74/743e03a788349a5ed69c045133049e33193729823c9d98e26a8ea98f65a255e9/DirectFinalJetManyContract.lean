import Q484.JointCrystal.ManyNode
namespace Q484.Signed.Direct
open Q484.Crystal Q484.JointCrystal Matrix
variable {σ : Type} {D : ℕ}

theorem manyNodeMatrix_entry (K : Type) [NormedField K] [IsUltrametricDist K]
    (node : ManyNode σ D) (s : σ) (i j : Fin 2) : ‖manyNodeMatrix K node s i j‖ ≤ 1 := by
  have mul {A B : Matrix (Fin 2) (Fin 2) K}
      (ha : ∀ i j, ‖A i j‖ ≤ 1) (hb : ∀ i j, ‖B i j‖ ≤ 1)
      (i j : Fin 2) : ‖(A*B) i j‖ ≤ 1 := by
    rw [Matrix.mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro k _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha i k)).trans (hb k j)
  have up (n : ℕ) (i j : Fin 2) : ‖upperShear (n:K) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [upperShear, IsUltrametricDist.norm_natCast_le_one]
  have low (n : ℕ) (i j : Fin 2) : ‖lowerShear (n:K) i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp [lowerShear, IsUltrametricDist.norm_natCast_le_one]
  exact mul (mul (mul (mul (up _) (low _)) (up _)) (low _)) (up _) i j

theorem manyNodeMatrix_contract {K : Type} [NormedField K] [IsUltrametricDist K]
    (node : ManyNode σ D) (s : σ) (v : Fin 2 → K) : ‖manyNodeMatrix K node s *ᵥ v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simp only [mulVec,dotProduct]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro j _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (manyNodeMatrix_entry K node s i j)).trans
    (norm_le_pi_norm v j)

#print axioms manyNodeMatrix_entry
#print axioms manyNodeMatrix_contract
end Q484.Signed.Direct
