import Q484.SingleCrystal.ChainFinalBudget
namespace Q484.JointCrystal
open NumberField Q484.Local
open scoped Classical
theorem centerConjBudget {F : Type} [Field F] [NumberField F]
    {m exponent cut : ℕ} {R W : ℝ} (hm : 1 ≤ m) (hr : 4 ≤ R) (hW : 1 ≤ W)
    (ht : ballThreshold F ≤ (m:ℝ)) (hc : (cut:ℝ) ≤ m * R^(exponent+4))
    (hw : Real.log W ≤ m * R^(exponent+4)) :
    let bits := 2*m+cut
    let H := bits * Real.log 2 + Real.log W
    Real.exp (ballThreshold F) ≤ 2^bits * ((1/2:ℝ)^cut) ∧
    ∃ B : ℕ, ballThreshold F + (⌈R^31⌉₊^2:ℕ) * H ≤ B * Real.log 2 ∧
      H / Real.log 2 ≤ m * R^(exponent+72) ∧ (B:ℝ) ≤ m*R^(exponent+72) := by
  intro bits H
  have r1 : 1 ≤ R := by linarith
  have hL : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have ml : (m:ℝ) ≤ m * R^(exponent+4) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ r1)
  have ml' : (m:ℝ) ≤ m * R^(exponent+6) := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ r1)
  have hh : H ≤ m * R^(exponent+6) := calc
    H ≤ 4 * ((m:ℝ)*R^(exponent+4)) := by
      have t := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) bits)
      unfold H
      unfold bits at t ⊢
      push_cast at *
      linarith
    _ ≤ R^2 * ((m:ℝ)*R^(exponent+4)) := by gcongr; nlinarith
    _ = _ := by rw [show exponent+6 = exponent+4+2 by omega,pow_add R (exponent+4) 2]; ring
  constructor
  · unfold bits
    rw [pow_add, mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,mul_one]
    rw [← Real.exp_log (by positivity : (0:ℝ) < 2^(2*m)),Real.log_pow,Real.exp_le_exp]
    push_cast
    exact ht.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
  · have hp := Real.log_nonneg hW
    have hl : 0 < Real.log 2 := by linarith
    obtain ⟨B,hb,h₁,h₂,_⟩ := chainBudgetRound (M:=1) (P:=⌈R^31⌉₊^2) (A:=H)
      hm hr rfl (by simpa using r1) (by unfold H; positivity) le_rfl (ht.trans ml') hh
    exact ⟨B,by simpa using hb,h₁,h₂⟩
#print axioms centerConjBudget
end Q484.JointCrystal
