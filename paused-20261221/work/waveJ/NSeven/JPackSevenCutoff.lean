import JPackSevenShell
namespace Q484.PackSeven

theorem cutoff_decay {B r : ℝ} (q h : ℕ) (hB : 0 ≤ B)
    (hs : (2 : ℝ)^h * (⌈4*B⌉₊ : ℝ) < r) :
    (B / r)^q ≤ (1/4 : ℝ)^q * ((1/2 : ℝ)^q)^h := by
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hs
  have hb : (2 : ℝ)^h * (4 * B) ≤ r :=
    (mul_le_mul_of_nonneg_left (Nat.le_ceil (4*B))
      (by positivity : (0 : ℝ) ≤ 2^h)).trans hs.le
  have hratio : B / r ≤ (1/4 : ℝ) * (1/2 : ℝ)^h := by
    rw [div_pow, one_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ hr (by positivity)]
    nlinarith only [hb]
  calc
    _ ≤ ((1/4 : ℝ) * (1/2 : ℝ)^h)^q :=
      pow_le_pow_left₀ (div_nonneg hB hr.le) hratio _
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm h q, pow_mul]

theorem cutoff_tail (f : ℕ → ℝ) (q H D : ℕ)
    (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ n, f n ≤ (2 : ℝ)^H * (1/4 : ℝ)^q *
        ((2 : ℝ)^D * (1/2 : ℝ)^q)^n)
    (hH : H + 1 ≤ q) (hD : D + 1 ≤ q) :
    Summable f ∧ (∑' n, f n) ≤ (1/2 : ℝ)^q := by
  have hbudget : ∀ k : ℕ, k + 1 ≤ q → (2 : ℝ)^k * (1/2 : ℝ)^q ≤ 1/2 := by
    intro k hk
    calc
      _ ≤ (2 : ℝ)^k * (1/2 : ℝ)^(k+1) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
            (by norm_num : (1/2 : ℝ) ≤ 1) hk) (by positivity)
      _ = 1/2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have hfront : (2 : ℝ)^H * (1/4 : ℝ)^q ≤ (1/2 : ℝ)^(q+1) := by
    calc
      _ = ((2 : ℝ)^H * (1/2 : ℝ)^q) * (1/2 : ℝ)^q := by
        rw [mul_assoc, ← mul_pow]
        norm_num
      _ ≤ (1/2 : ℝ) * (1/2 : ℝ)^q :=
        mul_le_mul_of_nonneg_right (hbudget H hH) (by positivity)
      _ = (1/2 : ℝ)^(q+1) := by rw [pow_succ, mul_comm]
  apply geometric_tail f q hf
  intro n
  exact (hb n).trans (mul_le_mul hfront
    (pow_le_pow_left₀ (by positivity) (hbudget D hD) n) (by positivity) (by positivity))

theorem cutoff_actual (f r : ℕ → ℝ) (C η : ℝ) (q H J d : ℕ)
    (hC : 0 ≤ C) (hη : 0 < η) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ n, (2 : ℝ)^n * (⌈4*(C*q/η)⌉₊ : ℝ) < r n)
    (hb : ∀ n, f n ≤ (2 : ℝ)^H * ((2 : ℝ)^(J+d))^n * ((C*q/η)/r n)^q)
    (hH : H + 1 ≤ q) (hD : J+d+1 ≤ q) :
    Summable f ∧ (∑' n, f n) ≤ (1/2 : ℝ)^q := by
  refine cutoff_tail f q H (J+d) hf ?_ hH hD
  intro n
  refine (hb n).trans ?_
  refine (mul_le_mul_of_nonneg_left (cutoff_decay q n (by positivity) (hs n))
    (by positivity : 0 ≤ (2 : ℝ)^H * ((2 : ℝ)^(J+d))^n)).trans ?_
  rw [mul_pow ((2 : ℝ)^(J+d))]
  exact le_of_eq (by ring)

end Q484.PackSeven
