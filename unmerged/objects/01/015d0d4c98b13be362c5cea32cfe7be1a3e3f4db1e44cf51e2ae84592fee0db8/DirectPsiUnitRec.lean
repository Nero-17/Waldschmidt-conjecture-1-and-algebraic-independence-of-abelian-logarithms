import Mathlib

namespace Q484.Signed.Direct

theorem psiUnitRec (a : ℕ → ℂ) (ha : a 0 = 1)
    (recurrence : ∀ n : ℕ, 7 ≤ n →
      ((n:ℂ)-6)*((n:ℂ)+1)*a n = 6*∑ k ∈ Finset.Ico 1 n, a k*a (n-k)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ h : ℕ, ‖a h‖ ≤ B^h := by
  let B := (Finset.range 12).sup' (by simp) (fun k => ‖a k‖)
  have hinit (k : ℕ) (hk : k < 12) : ‖a k‖ ≤ B :=
    Finset.le_sup' (fun i => ‖a i‖) (Finset.mem_range.mpr hk)
  have hb : 1 ≤ B := by simpa [ha] using hinit 0 (by decide)
  refine ⟨B,hb,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 12
    · by_cases hz : n = 0
      · simp [hz,ha]
      exact (hinit n hn).trans (by simpa using pow_le_pow_right₀ hb
        (show 1 ≤ n by omega))
    have hn' : (12:ℝ) ≤ n := by exact_mod_cast (show 12 ≤ n by omega)
    have hsum : ‖∑ k ∈ Finset.Ico 1 n, a k*a (n-k)‖ ≤ ((n-1:ℕ):ℝ)*B^n := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans (b := ∑ _k ∈ Finset.Ico 1 n, B^n) ?_ ?_
      · refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
        rw [norm_mul]
        refine (mul_le_mul (ih k hk₂) (ih (n-k) (by omega)) (norm_nonneg _)
          (pow_nonneg (zero_le_one.trans hb) _)).trans ?_
        rw [← pow_add,Nat.add_sub_of_le hk₂.le]
      · simp [Nat.card_Ico]
    have h := congrArg norm (recurrence n (by omega))
    have h₁ : ‖(n:ℂ)-6‖ = (n:ℝ)-6 := by
      simpa using (Complex.norm_real ((n:ℝ)-6)).trans (Real.norm_of_nonneg (by linarith))
    have h₂ : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
      simpa using (Complex.norm_real ((n:ℝ)+1)).trans (Real.norm_of_nonneg (by positivity))
    rw [norm_mul,norm_mul,h₁,h₂,norm_mul,Complex.norm_ofNat] at h
    apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)-6)*(n+1) from
      mul_pos (by linarith) (by positivity))
    rw [h]
    refine (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 6)).trans ?_
    rw [← mul_assoc,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)-12)])
      (pow_nonneg (zero_le_one.trans hb) _)

#print axioms psiUnitRec
end Q484.Signed.Direct
