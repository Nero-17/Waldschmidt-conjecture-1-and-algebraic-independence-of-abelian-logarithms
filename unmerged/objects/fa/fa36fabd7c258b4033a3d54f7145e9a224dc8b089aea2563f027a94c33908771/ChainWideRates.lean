import Q484.SingleCrystal.ChainWideCoeff
namespace Q484.JointCrystal
open Q484.Scales
theorem chainWideRates {m D d₀ k v : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ smoothR m) :
    let R := smoothR m
    let b := max (v + 3) (max (d₀+1) (k+66+2) + 1)
    let dBox := max (k+75) (b+6)
    let M := ⌈precision 0 m D * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    v+3 ≤ b ∧ max ⌈((d₀+1:ℕ):ℝ)⌉₊ (k+66+2) + 1 ≤ b ∧
    k+75 ≤ dBox ∧ b+7 ≤ dBox+1 ∧
    (2:ℝ)^(-((m:ℝ)*R^((d₀+1:ℕ):ℝ))) ≤ (1/2:ℝ)^(M/4) := by
  intro R b dBox M
  refine ⟨le_max_left _ _,by rw [Nat.ceil_natCast]; exact le_max_right _ _,le_max_left _ _,?_,?_⟩
  · exact Nat.succ_le_succ (le_max_right _ _)
  · have h1 : 1 ≤ R := by change 2 ≤ R at hr; linarith
    have hx : 1 ≤ (m:ℝ)*R^((d₀+1:ℕ):ℝ) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (Real.one_le_rpow h1 (by positivity))
    have hm' : (M:ℝ) ≤ (m:ℝ)*R^((d₀+1:ℕ):ℝ)+1 := by
      unfold M precision
      rw [mul_zero,Real.rpow_zero,mul_one]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have ht : ((M/4:ℕ):ℝ)*4 ≤ M := by exact_mod_cast Nat.div_mul_le_self M 4
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
#print axioms chainWideRates
end Q484.JointCrystal
