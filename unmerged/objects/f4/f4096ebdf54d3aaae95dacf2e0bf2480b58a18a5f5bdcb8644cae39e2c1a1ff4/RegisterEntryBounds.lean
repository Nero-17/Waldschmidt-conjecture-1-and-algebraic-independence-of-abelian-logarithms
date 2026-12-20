import Mathlib
namespace Q484.Signed

theorem registerEntryBounds {M : ℕ} (hm : 2 ≤ M) {cost : ℝ}
    (hcost : cost ≤ (M:ℝ)^12) :
    let cap := (2:ℝ)^((M:ℝ)^12)
    let entryCap := (2:ℝ)^((M:ℝ)^13)
    let fee := max cap ((2:ℝ)^cost)
    1 + 2/(2:ℝ)^(M^14) ≤ entryCap ∧
    (2:ℝ)^cost ≤ fee ∧ fee + 2/(2:ℝ)^(M^14) ≤ entryCap ∧
    fee ≤ (2:ℝ)^(M^14) ∧ cap ≤ entryCap := by
  intro cap entryCap fee
  have hm₁ : 1 ≤ M := by omega
  have hp : 1 ≤ M^12 := one_le_pow₀ hm₁
  have he : fee = cap := max_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hcost)
  have hcap : cap = (2:ℝ)^(M^12) := by
    unfold cap
    rw [← Nat.cast_pow, Real.rpow_natCast]
  have hen : entryCap = (2:ℝ)^(M^13) := by
    unfold entryCap
    rw [← Nat.cast_pow, Real.rpow_natCast]
  have hc : 2 ≤ cap := by
    rw [hcap]
    simpa using pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hp
  have hupper : cap+cap ≤ entryCap := by
    rw [hcap,hen,← mul_two,← pow_succ]
    apply pow_le_pow_right₀ (by norm_num)
    rw [show M^13 = M^12*M by ring]
    have h := Nat.mul_le_mul_left (M^12) hm
    omega
  have htail : 2/(2:ℝ)^(M^14) ≤ cap :=
    (div_le_self (by norm_num : (0:ℝ)≤2) (one_le_pow₀ (by norm_num))).trans hc
  refine ⟨(add_le_add (by linarith : 1 ≤ cap) htail).trans hupper, le_max_right _ _, ?_, ?_, by linarith⟩
  · rw [he]
    exact (add_le_add le_rfl htail).trans hupper
  · rw [he,hcap]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right hm₁ (by decide))
end Q484.Signed

