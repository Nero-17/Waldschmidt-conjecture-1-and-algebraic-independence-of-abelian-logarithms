import Q484.SingleCrystal.ChainFinalBudget
namespace Q484.JointCrystal
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem chainJetRound {m exponent u D : ℕ} {R M L A B H T : ℝ}
    (hm : 1 ≤ m) (hr : 4 ≤ R) (he : u+134 ≤ exponent+6)
    (hd : (D:ℝ) ≤ m * R^u)
    (hM : 0 ≤ M) (hm' : M ≤ m * R^u * R^6)
    (hl : 0 ≤ L) (hl' : L ≤ m * R^u * R^6)
    (ha : A ≤ R^132) (hb : B ≤ R^132) (hh : 0 ≤ H) (hh' : H ≤ R^132)
    (ht : T ≤ m * R^(exponent+6)) :
    ∃ bits : ℕ, 0 ≤ M + H*D + L ∧
      T + (⌈R^31⌉₊^2:ℕ)*(M + H*D + L) ≤ bits * Real.log 2 ∧
      (max 0 M + A*D + L)/Real.log 2 ≤ m*R^(exponent+72) ∧
      (bits:ℝ) ≤ m*R^(exponent+72) ∧
      (M + (B+A)*D + L)/Real.log 2 ≤ m*R^(exponent+72) := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  let U := m * R^u * R^132
  have hU : 0 ≤ U := by unfold U; positivity
  have h6 : m * R^u * R^6 ≤ U :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by decide : 6 ≤ 132)) (by positivity)
  have hmul (x : ℝ) (hx : x ≤ R^132) : x * D ≤ U := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg D) |>.trans
      (mul_le_mul_of_nonneg_right hd (by positivity))
  have hprice : 4 * U ≤ m * R^(exponent+6) := calc
    _ ≤ R^2 * U := mul_le_mul_of_nonneg_right (by nlinarith) hU
    _ = m * R^(u+134) := by
      unfold U
      rw [show u+134 = u+132+2 by omega, pow_add R (u+132) 2, pow_add R u 132]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 he) (by positivity)
  have hrow : M + H*D + L ≤ 4*U := by linarith [hm'.trans h6,hl'.trans h6,hmul H hh']
  obtain ⟨bits,hbits,hcap,hsize,hbudget⟩ := chainBudgetRound (M:=1) (A:=4*U) hm hr
    (P := ⌈R^31⌉₊^2) rfl (by simpa using hr1) (show 0 ≤ 4*U by positivity) le_rfl ht hprice
  simp only [Nat.cast_one,one_mul] at hbits hbudget
  refine ⟨bits, by positivity, le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hrow (by positivity))) hbits, ?_,hsize,?_⟩
  · rw [max_eq_right hM]
    exact le_trans (div_le_div_of_nonneg_right (by linarith [hm'.trans h6,hl'.trans h6,hmul A ha])
      (by positivity)) hcap
  · rw [add_mul B A]
    exact le_trans (div_le_div_of_nonneg_right (by linarith [hm'.trans h6,hl'.trans h6, hmul A ha,hmul B hb]) (by positivity)) hbudget
#print axioms chainJetRound
end Q484.JointCrystal
