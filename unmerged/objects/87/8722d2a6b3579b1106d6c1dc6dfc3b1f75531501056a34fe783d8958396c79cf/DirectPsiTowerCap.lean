import Q484.SignedFull.DirectPsiRowM
namespace Q484.Signed.Direct
set_option maxHeartbeats 600000

theorem psiTowerCap (m b a : ℕ) (R : ℝ) (hr : 2 ≤ R) (hm : 1 ≤ m) :
    let C := 2*b+(a+1+1)+200
    let cM := ((b+(a+1+1)+271:ℕ):ℝ)
    let Y := (m:ℝ)*R^(b+(a+1+1)+200)
    let recvHeight := Y*R^70
    let M := (m:ℝ)*R^(b+(a+1+1)+271)
    let cap := (m:ℝ)*R^((C+129:ℕ):ℝ)
    0 ≤ recvHeight ∧ 0 ≤ M ∧ recvHeight ≤ M ∧ recvHeight + R^192 ≤ M ∧
    recvHeight ≤ cap*Real.log 2 ∧ recvHeight ≤ cap ∧
    M ≤ (m:ℝ)*R^cM ∧ (m:ℝ)*R^25 ≤ M := by
  intro C cM Y recvHeight M cap
  have h1 : 1 ≤ R := by linarith
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 : 0 ≤ recvHeight := by unfold recvHeight Y; positivity
  have he : recvHeight = (m:ℝ)*R^(b+(a+1+1)+270) := by
    unfold recvHeight Y
    rw [mul_assoc, ← pow_add]
  have h₂ : 2*recvHeight ≤ M := by
    rw [he,mul_comm 2]
    unfold M
    rw [pow_succ R (b+(a+1+1)+270),← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hc : M ≤ cap := by
    unfold cap M
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by unfold C; omega)) (by positivity)
  have hp : R^192 ≤ recvHeight := by
    rw [he]
    exact (pow_le_pow_right₀ h1 (by omega : 192 ≤ b+(a+1+1)+270)).trans
      (le_mul_of_one_le_left (by positivity) hm1)
  have hv : recvHeight ≤ M := by linarith only [h₂,h0]
  refine ⟨h0,h0.trans hv,hv,by linarith only [hp,h₂],?_,hv.trans hc,?_,?_⟩
  · calc
      _ ≤ 2*recvHeight*Real.log 2 := by
        nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2*Real.log 2 by linarith [Real.log_two_gt_d9]) h0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h₂.trans hc) (Real.log_pos (by norm_num)).le
  · unfold cM M
    rw [Real.rpow_natCast]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (Nat.cast_nonneg _)
#print axioms psiTowerCap
end Q484.Signed.Direct
