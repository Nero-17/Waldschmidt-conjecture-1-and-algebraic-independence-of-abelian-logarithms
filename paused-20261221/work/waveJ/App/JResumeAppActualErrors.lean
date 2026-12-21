import JZAppTail

namespace Q484.JAppHetero
open Real

theorem two_error_budget {l ε A R u : ℝ} (n b q : ℕ) (huq : 0 ≤ u * q - (1-u) * b) (he : 0 ≤ ε)
    (h : A / 2 + (n : ℝ) * (logb 2 (1 + 3 * ε) - l) ≤ -R) :
    (2 : ℝ) ^ (A / 2) *
      (∑ j ∈ (Finset.range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
        ε ^ j * (1 + ε) ^ (n-j) * (n.choose j : ℝ)) ≤ (2 : ℝ) ^ (-R) ∧
    ∀ j : ℕ, j ≤ n → u * n < (j : ℝ) → ∀ z g : ℤ,
      ∃ a : ℤ, ((2 : ℝ)^q * g)^j * ((z : ℝ) / 2^b)^(n-j) =
        2 ^ ⌈(u * q - (1-u) * b) * n⌉₊ * (a : ℝ) := by
  refine ⟨amplified_tail_le25 n he h, ?_⟩
  intro j hj hu z g
  let r := ⌈(u * q - (1-u) * b) * n⌉₊
  have hq : (u * q - (1-u) * b) * n + (b : ℝ) * (n - j : ℕ) ≤ (q : ℝ) * j := by
    rw [Nat.cast_sub hj]
    nlinarith [mul_le_mul_of_nonneg_right hu.le (show 0 ≤ (q : ℝ) + b by positivity)]
  have hb : b * (n - j) ≤ q * j := by
    have hn := mul_nonneg huq (Nat.cast_nonneg (α := ℝ) n)
    exact_mod_cast (show (b : ℝ) * (n - j : ℕ) ≤ (q : ℝ) * j by linarith)
  have hr : r ≤ q * j - b * (n - j) := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hb, Nat.cast_mul, Nat.cast_mul]
    linarith
  have hf : (2 : ℝ)^(q*j) =
      2^r * 2^(b*(n-j)) * 2^(q*j - (r+b*(n-j))) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by omega)]
  refine ⟨2 ^ (q*j - (r+b*(n-j))) * g^j * z^(n-j), ?_⟩
  push_cast
  rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, hf, ← mul_div_assoc]
  apply (div_eq_iff (by positivity)).mpr
  unfold r
  ring

end Q484.JAppHetero