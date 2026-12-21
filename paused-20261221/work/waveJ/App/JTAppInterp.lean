import Mathlib
namespace Q484
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {z : ι → ℂ} {δ : ℝ}

theorem jtAppBasis (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    (∏ k ∈ s.erase i, (z j - z k) / (z i - z k)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro k hk
    obtain ⟨hki, hks⟩ := Finset.mem_erase.mp hk
    exact div_self (norm_pos_iff.mp (hδ.trans_le (hsep i hi k hks (Ne.symm hki))))
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩) (by simp)

theorem jtAppInterp (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (f : ι → ℂ) {j : ι} (hj : j ∈ s) :
    (∑ i ∈ s, f i * ∏ k ∈ s.erase i, (z j - z k) / (z i - z k)) = f j := by
  rw [Finset.sum_eq_single_of_mem j hj]
  · rw [jtAppBasis hδ hsep hj hj, if_pos rfl, mul_one]
  · intro i hi hij
    rw [jtAppBasis hδ hsep hi hj, if_neg hij, mul_zero]

theorem jtAppInterpWeighted (hδ : 0 < δ)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ ‖z i - z j‖)
    (f w : ι → ℂ) :
    (∑ i ∈ s, f i * ∑ j ∈ s, w j * ∏ k ∈ s.erase i, (z j - z k) / (z i - z k)) =
      ∑ j ∈ s, w j * f j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  conv_rhs => rw [← jtAppInterp hδ hsep f hj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _
end Q484
