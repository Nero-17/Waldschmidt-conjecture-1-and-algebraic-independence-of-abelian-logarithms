import Q484.SignedFull.DirectPsiRowSample
namespace Q484.HeightGrid
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
theorem singlePsiScale23 (R A threshold : ℝ) (b J D : ℕ) (hr : 2 ≤ R) (ha : 1 ≤ A)
    (hj : (J:ℝ) ≤ A) (hd : (D:ℝ) ≤ R) (hf : threshold / Real.log 2 ≤ A) :
    let P := A*R^(b+11)*R^70
    let price := P*R^70
    ∃ G : ℝ, 1 ≤ G ∧ threshold / Real.log 2 ≤ G ∧ 0 ≤ P ∧
      P + Real.log (((J+1)^D : ℕ):ℝ) ≤ G * Real.log 2 ∧
      G * R^66 * Real.log 2 + P + Real.log (((J+1)^D : ℕ):ℝ) ≤ price ∧
      G * R^66 ≤ price ∧ P ≤ price ∧ P + Real.log (((J+1)^D : ℕ):ℝ) / Real.log 2 ≤ price := by
  intro P price
  have hr1 : 1 ≤ R := by linarith
  have ha0 : 0 ≤ A := by linarith
  have hp : A * R ≤ P := by
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (show b+11 ≠ 0 by omega)) ha0).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr1))
  have hap : A ≤ P := (le_mul_of_one_le_right ha0 hr1).trans hp
  have hp0 := ha0.trans hap
  have hl : Real.log (((J+1)^D : ℕ):ℝ) ≤ P := by
    rw [Nat.cast_pow,Real.log_pow,Nat.cast_add,Nat.cast_one]
    have h := Real.log_le_sub_one_of_pos (show 0 < (J:ℝ)+1 by positivity)
    exact (mul_le_mul_of_nonneg_left (show Real.log ((J:ℝ)+1) ≤ A by linarith)
      (Nat.cast_nonneg D)).trans (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_left hd ha0).trans hp)
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hbase : P ≤ P * R^66 := le_mul_of_one_le_right hp0 (one_le_pow₀ hr1)
  have h4 : 16 ≤ R^4 := by
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) hr 4
    norm_num at h
    exact h
  have hbig : P * R^66 * 16 ≤ price := by
    unfold price
    rw [show (70:ℕ) = 66+4 by decide,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hlog := mul_le_mul_of_nonneg_left h2 hp0
  have hlog' := mul_le_mul_of_nonneg_left h3 (show 0 ≤ P * R^66 by positivity)
  have hdiv : Real.log (((J+1)^D : ℕ):ℝ) / Real.log 2 ≤ 2 * P :=
    (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr (by linarith)
  refine ⟨4*P, ?_, ?_, hp0, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only
    [ha,hap,hp0,hf,hl,hbase,hbig,hlog,hlog',hdiv]
#print axioms singlePsiScale23
end Q484.HeightGrid

