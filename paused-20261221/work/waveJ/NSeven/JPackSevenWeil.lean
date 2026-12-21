import Mathlib
namespace Q484.PackSeven

theorem weil_component_separation {ι α : Type*} [Fintype ι]
    (m : ι → ℕ) (B : ι → ℝ) (err : ℝ)
    (a : α → ℝ) (w : ι → α → ℝ)
    (h : ∀ x, Real.log (1 / a x) ≤ err + ∑ i, (m i : ℝ) * w i x)
    (hw : ∀ i x, w i x ≤ B i) (ha : ∀ x, 0 < a x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c ≤ a x := by
  refine ⟨Real.exp (-(err + ∑ i, (m i : ℝ) * B i)), Real.exp_pos _, ?_⟩
  intro x
  have hsum : (∑ i, (m i : ℝ) * w i x) ≤ ∑ i, (m i : ℝ) * B i := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hw i x) (Nat.cast_nonneg _)
  have hlog : Real.log (1 / a x) ≤ err + ∑ i, (m i : ℝ) * B i :=
    (h x).trans (add_le_add le_rfl hsum)
  rw [one_div, Real.log_inv] at hlog
  calc
    _ ≤ Real.exp (Real.log (a x)) := by apply Real.exp_le_exp.mpr; linarith
    _ = a x := Real.exp_log (ha x)

theorem common_finite_bounds {I : Type*} [Fintype I] {δ : ℝ} (hδ : 0 < δ)
    (B r : I → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ s < δ ∧ ∀ i, B i ≤ b ∧ s ≤ r i := by
  classical
  suffices h : ∀ t : Finset I, ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ s < δ ∧
      ∀ i ∈ t, B i ≤ b ∧ s ≤ r i by
    obtain ⟨b,s,hb,hs,hlt,hall⟩ := h Finset.univ
    exact ⟨b,s,hb,hs,hlt,fun i => hall i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨1, δ/2, by norm_num, by positivity, by linarith, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨b,s,hb,hs,hlt,hall⟩ := ih
    refine ⟨max b (B i), min s (r i), hb.trans_le (le_max_left _ _), lt_min hs (hr i),
      lt_of_le_of_lt (min_le_left _ _) hlt, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨le_max_right _ _, min_le_right _ _⟩
    · exact ⟨(hall j hj).1.trans (le_max_left _ _), (min_le_left _ _).trans (hall j hj).2⟩

end Q484.PackSeven
