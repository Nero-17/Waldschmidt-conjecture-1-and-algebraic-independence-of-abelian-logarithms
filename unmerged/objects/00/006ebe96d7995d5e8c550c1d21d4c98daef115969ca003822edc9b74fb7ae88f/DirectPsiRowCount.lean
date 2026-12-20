import Q484.SignedFull.DirectPsiTotalCard
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial

noncomputable def psiRowCount (m r cut d J D₀ : ℕ) (growth M L : ℝ) : ℝ :=
  Real.log (((cut:ℝ)+1)^(m+1)) + J*Real.log (max 1 ((d:ℝ)*d)) +
  (max 0 growth + M * (D₀+J*2:ℕ) + Real.log ((((D₀+J*2:ℕ):ℝ)+1)^r)) + cut*Real.log L

theorem psiRowCount_nonneg (m r cut d J D₀ : ℕ) (growth M L : ℝ) (hM : 0 ≤ M)
    (hL : 1 ≤ L) : 0 ≤ psiRowCount m r cut d J D₀ growth M L := by
  unfold psiRowCount
  exact add_nonneg (add_nonneg (add_nonneg
    (Real.log_nonneg (one_le_pow₀ (by simp <;> positivity)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))))
    (add_nonneg (add_nonneg (le_max_left _ _) (mul_nonneg hM (Nat.cast_nonneg _)))
      (Real.log_nonneg (one_le_pow₀ (by simp <;> positivity)))))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL))

theorem psiRowCount_bound {I₀ J₀ A F : Type} [Field F] [Fintype (MarkParam I₀ J₀)]
    (P : ChosenTotalSeries I₀ J₀ A F) (hh : ∀ h, (PowerSeries.coeff h P).IsHomogeneous h)
    (r cut d J D₀ : ℕ) (growth M L : ℝ) (hL : 1 ≤ L) (l : ℕ) (hl : l ≤ J) :
    (∑ h ∈ Finset.range (cut+1), ∑ _t ∈ chosenTotalTerms P h,
      ((d:ℝ)*d)^l * Real.exp (max 0 growth + M * (D₀+J*2:ℕ) +
        Real.log ((((D₀+J*2:ℕ):ℝ)+1)^r)) * L^h) ≤
      Real.exp (psiRowCount (Fintype.card (MarkParam I₀ J₀)) r cut d J D₀ growth M L) := by
  let m := Fintype.card (MarkParam I₀ J₀)
  let E := Real.exp (max 0 growth + M * (D₀+J*2:ℕ) +
        Real.log ((((D₀+J*2:ℕ):ℝ)+1)^r))
  have hE : 0 < E := Real.exp_pos _
  have hd : ((d:ℝ)*d)^l ≤ (max 1 ((d:ℝ)*d))^J :=
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hl)
  refine le_trans (b := ∑ _h ∈ Finset.range (cut+1),
    ((cut:ℝ)+1)^m * ((max 1 ((d:ℝ)*d))^J * E * L^cut)) ?_ ?_
  · refine Finset.sum_le_sum fun h hh' => ?_
    have hc : h ≤ cut := Nat.le_of_lt_succ (Finset.mem_range.mp hh')
    have ht : ((chosenTotalTerms P h).card:ℝ) ≤ ((cut:ℝ)+1)^m := by
      exact_mod_cast (chosenTotalTerms_card P h (hh h)).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right hc 1) m)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul ht (mul_le_mul (mul_le_mul_of_nonneg_right hd hE.le)
      (pow_le_pow_right₀ hL hc) (by positivity) (by positivity)) (by positivity) (by positivity)
  · rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,Nat.cast_add,Nat.cast_one]
    unfold psiRowCount
    rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by positivity),
      Real.exp_nat_mul,Real.exp_log (by positivity),Real.exp_nat_mul,
      Real.exp_log (by linarith : 0 < L),pow_succ]
    dsimp [m,E]
    exact le_of_eq (by ring)

#print axioms psiRowCount_nonneg
#print axioms psiRowCount_bound
end Q484.Signed.Direct
