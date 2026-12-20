import Q484.SignedFull.DirectPsiRowM
namespace Q484.CompareFull.Split
open Q484.Signed.Direct

theorem chosenTowerM (m : ℕ) (R : ℝ) (b a : ℕ) (hr : 2 ≤ R) (hm : 1 ≤ m)
    {u v : ℕ} (hu : u ≤ b+a+270) (hv : v ≤ b+a+270)
    {recv recvHeight : ℝ} (hrcv : recv ≤ (m:ℝ)*R^u) (hbc : recvHeight ≤ (m:ℝ)*R^v) :
    let M := (m:ℝ)*R^(b+a+271)
    0 ≤ M ∧ recv ≤ M ∧ recvHeight + R^192 ≤ M := by
  intro M
  have hr1 : 1 ≤ R := by linarith
  have bound (j : ℕ) (hj : j ≤ b+a+270) :
      (m:ℝ)*R^j ≤ (m:ℝ)*R^(b+a+70+200) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (Nat.cast_nonneg _)

  have h' : (m:ℝ)*R^(b+a+70+200) + R^192 ≤ M := by
    have hpow : 0 ≤ (m:ℝ)*R^(b+a+270) := by positivity
    have h192 : R^192 ≤ (m:ℝ)*R^(b+a+270) :=
      (pow_le_pow_right₀ hr1 (by omega : 192 ≤ b+a+270)).trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm))
    change (m:ℝ)*R^(b+a+270) + R^192 ≤ (m:ℝ)*R^(b+a+270+1)
    rw [pow_succ R (b+a+270), ← mul_assoc]
    linarith only [h192,mul_le_mul_of_nonneg_left hr hpow]
  exact ⟨by unfold M; positivity, (hrcv.trans (bound u hu)).trans
    ((le_add_of_nonneg_right (by positivity : 0 ≤ R^192)).trans h'),
    (add_le_add (hbc.trans (bound v hv)) le_rfl).trans h'⟩

theorem chosenTowerRowM (m : ℕ) (R : ℝ) (b a : ℕ) (hr : 2 ≤ R) (hm : 1 ≤ m)
    {u v : ℕ} (hu : u ≤ b+a+200) (hv : v ≤ b+a+270) :
    let M := (m:ℝ)*R^(b+a+271)
    0 ≤ (m:ℝ)*R^v ∧ 0 ≤ M ∧ (m:ℝ)*R^u*R^70 ≤ M ∧ (m:ℝ)*R^v+R^192 ≤ M := by
  intro M
  exact ⟨by positivity, chosenTowerM m R b a hr hm (u:=u+70) (by omega) hv
    (by rw [mul_assoc, ← pow_add]) le_rfl⟩

#print axioms chosenTowerM
#print axioms chosenTowerRowM
end Q484.CompareFull.Split
