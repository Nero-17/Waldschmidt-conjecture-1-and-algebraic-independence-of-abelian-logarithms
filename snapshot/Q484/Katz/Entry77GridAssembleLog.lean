import Q484.Katz.Entry77GridAssemblePrice
namespace Q484.Katz
set_option maxHeartbeats 1200000

theorem entry77GridAssembleLog (A : Option Unit → ℝ) (den k : Option Unit → ℕ)
    (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 < den i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      Real.log (entry77GridCommonBound A n) + Real.log (entry77GridCommonDen den k n) ≤
        C*(1+Real.log n) := by
  have ha := hA none
  have hb := hA (some ())
  have hd₀ := hd none
  have hd₁ := hd (some ())
  have h₀ := Real.log_nonneg (show (1:ℝ) ≤ den none by exact_mod_cast hd₀)
  have h₁ := Real.log_nonneg (show (1:ℝ) ≤ den (some ()) by exact_mod_cast hd₁)
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨Real.log 2 + A none + A (some ()) + 1 +
    k none * (Real.log (den none) + 1) +
    k (some ()) * (Real.log (den (some ())) + 1),by positivity,?_⟩
  intro n hn
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  let s := (A none + A (some ()))*(1+Real.log n)
  have hs : 1 ≤ Real.exp s := Real.one_le_exp_iff.mpr (by unfold s; positivity)
  have hB : Real.log (entry77GridCommonBound A n) ≤ Real.log 2 + s := by
    have h : (entry77GridCommonBound A n : ℝ) ≤ 2 * Real.exp s := by
      refine (Nat.ceil_lt_add_one (show 0 ≤ Real.exp s by positivity)).le.trans ?_
      linarith
    have hpos : 0 < entry77GridCommonBound A n := Nat.ceil_pos.mpr (Real.exp_pos _)
    have l := Real.log_le_log (by exact_mod_cast hpos) h
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at l
  unfold entry77GridCommonDen
  simp only [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity : (n:ℝ) ≠ 0)
    (by positivity : ((den none:ℝ)*n)^k none ≠ 0)]
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  unfold s at hB
  linarith only [hB,mul_nonneg h₂ hl,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (k none)) h₀) hl,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (k (some ()))) h₁) hl]
#print axioms entry77GridAssembleLog
end Q484.Katz
