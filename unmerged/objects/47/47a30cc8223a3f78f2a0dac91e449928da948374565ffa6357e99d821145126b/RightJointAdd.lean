import Q484.SignedFull.RightSliceBounds
namespace Q484.HeightGrid
open Q484.Local Q484.AddChange MvPolynomial NumberField
variable {F : Type} [Field F] [NumberField F]

theorem joint_add_zero {P Q : F → Prop} {H G : ℝ} (h : jointEnvelope P H)
    (k : jointEnvelope Q G) :
    jointEnvelope (fun z => ∃ a b, P a ∧ (Q b ∨ b = 0) ∧ a+b=z)
      (H+G+Real.log 2) := by
  obtain ⟨u,a,hu,ha,hf,hi,hc⟩ := h
  obtain ⟨w,b,hw,hb,kf,ki,kc⟩ := k
  refine ⟨fun v => u v+w v, fun v => a v+b v+Real.log 2,
    fun v => add_nonneg (hu v) (hw v),
    fun v => add_nonneg (add_nonneg (ha v) (hb v)) (Real.log_nonneg (by norm_num)), ?_, ?_, ?_⟩
  · rintro v _ ⟨x,y,hx,hy,rfl⟩
    refine (map_add_le_max v _ _).trans (max_le ((hf v x hx).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hw v)))) ?_)
    rcases hy with hy | rfl
    · exact (kf v y hy).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hu v)))
    · simpa using (Real.exp_pos (u v+w v)).le
  · rintro v _ ⟨x,y,hx,hy,rfl⟩
    have hy' : ‖v.embedding y‖ ≤ Real.exp (a v+b v) := by
      rcases hy with hy | rfl
      · exact (ki v y hy).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (ha v)))
      · simpa using (Real.exp_pos (a v+b v)).le
    rw [map_add,Real.exp_add (a v+b v),Real.exp_log (by norm_num : (0:ℝ)<2),mul_two]
    exact (norm_add_le _ _).trans (add_le_add ((hi v x hx).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hb v)))) hy')
  · intro s
    have e := coefficientCost_output s u w (fun _ => 0) a b (fun _ => 0) 1
    have hz : coefficientCost s (fun _ => 0) (fun _ => 0) = 0 := by simp [coefficientCost]
    simp only [hz, add_zero, Nat.cast_one, one_add_one_eq_two] at e
    rw [e]
    exact add_le_add (add_le_add (hc s) (kc s)) le_rfl
end Q484.HeightGrid

