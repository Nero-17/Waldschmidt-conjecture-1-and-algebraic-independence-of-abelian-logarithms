import JPackOrbitDet

namespace Q484.N22Disk
variable {K : Type*} [NormedField K]

theorem running_majorant {q : ℕ} (hq : 1 < q)
    (a : ℕ → Matrix (Fin 2) (Fin 2) K) (ha : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → ∀ i j : Fin 2, ∃ m ≤ n/q, ∃ r s : Fin 2,
      ‖a n i j‖ ≤ (q : ℝ) * ‖a m r s‖) :
    ∃ M : ℕ → ℝ, M 0 = 1 ∧ (∀ n i j, ‖a n i j‖ ≤ M n) ∧
      ∀ n : ℕ, 0 < n → M n = (q : ℝ) * n := by
  let M : ℕ → ℝ := fun n => if n = 0 then 1 else (q : ℝ) * n
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have h1 (n : ℕ) : 1 ≤ M n := by
    unfold M
    split
    · exact le_rfl
    · exact one_le_mul_of_one_le_of_one_le hq1 (by exact_mod_cast (show 1 ≤ n by omega))
  have mono : Monotone M := by
    intro m n h
    by_cases hm : m = 0
    · simpa [M,hm] using h1 n
    · have hn : n ≠ 0 := by omega
      simp only [M, if_neg hm, if_neg hn]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg q)
  have hb (n : ℕ) (hn : 0 < n) : (q : ℝ) * M (n/q) ≤ M n := by
    by_cases hz : n/q = 0
    · simp only [M, if_neg hn.ne', if_pos hz]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show 1 ≤ n by omega)) (Nat.cast_nonneg q)
    · simp only [M, if_neg hn.ne', if_neg hz]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le n q) (Nat.cast_nonneg q)
  refine ⟨M,by simp [M],?_,?_⟩
  · intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i j
      by_cases hz : n = 0
      · subst n
        fin_cases i <;> fin_cases j <;> simp [ha, M, Matrix.one_apply]
      obtain ⟨m,hm,r,s,h⟩ := hrec n (Nat.pos_of_ne_zero hz) i j
      exact h.trans ((mul_le_mul_of_nonneg_left
        ((ih m (lt_of_le_of_lt hm (Nat.div_lt_self (Nat.pos_of_ne_zero hz) hq)) r s).trans
          (mono hm)) (Nat.cast_nonneg q)).trans (hb n (Nat.pos_of_ne_zero hz)))
  · intro n hn
    simp [M, hn.ne']

end Q484.N22Disk
