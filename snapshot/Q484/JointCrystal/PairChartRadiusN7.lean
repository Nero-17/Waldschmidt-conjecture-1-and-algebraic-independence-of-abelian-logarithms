import Q484.JointCrystal.PairChartSeriesN7

namespace Q484.Arch

theorem pairOrbitRowBoundN7 {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (i : I) (v : J → ℂ),
      ‖∑ j, A i j * v j‖ ≤ M * ‖v‖ := by
  classical
  refine ⟨1 + ∑ i, ∑ j, ‖A i j‖, le_add_of_nonneg_right (by positivity), ?_⟩
  intro i v
  have h : (∑ j, ‖A i j‖) ≤ ∑ r, ∑ j, ‖A r j‖ :=
    Finset.single_le_sum (f := fun r => ∑ j, ‖A r j‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  calc
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A i j‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _)

theorem pairChartRadiusN7 {I J : Type} [Fintype I] [Fintype J]
    (A : I → J → ℂ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (i : I) (x pole : ℂ) (ε : ℝ), 0 < ε →
      8 * ε ≤ ‖x - pole‖ →
      (∀ v : J → ℂ, ‖v‖ ≤ 2 * ε / M → 6 * ε ≤ ‖x + (∑ j, A i j * v j) - pole‖) ∧
      (∀ v : J → ℂ, ‖v‖ < 4 * ε / M → x + (∑ j, A i j * v j) ≠ pole) := by
  obtain ⟨M, hM, hL⟩ := pairOrbitRowBoundN7 A
  refine ⟨M, hM, ?_⟩
  intro i x pole ε hε hx
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have tri (y : ℂ) : ‖x - pole‖ ≤ ‖x + y - pole‖ + ‖y‖ := by
    calc
      _ = ‖(x + y - pole) - y‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  constructor
  · intro v hv
    have hv' := (le_div_iff₀ hm).mp hv
    rw [mul_comm] at hv'
    linarith [tri (∑ j, A i j * v j), hL i v]
  · intro v hv heq
    have hv' := (lt_div_iff₀ hm).mp hv
    rw [mul_comm] at hv'
    have ht := tri (∑ j, A i j * v j)
    rw [heq, sub_self, norm_zero] at ht
    linarith [hL i v]

#print axioms pairChartRadiusN7
end Q484.Arch
