import Q484.HeightFull.ChosenTorsionPsiRows

namespace Q484.Signed.Direct
noncomputable section

def directPsiRowA (n c : ℕ) : ℝ :=
  Real.log (1 + c * (((n:ℝ)+1)^c * (((n:ℝ)+1)^c + 1))) / Real.log 2

theorem directPsiRowA_nonneg (n c : ℕ) : 0 ≤ directPsiRowA n c :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)

theorem directPsiRowA_eq (n c : ℕ) :
    (2:ℝ)^directPsiRowA n c = 1 + c * (((n:ℝ)+1)^c * (((n:ℝ)+1)^c + 1)) :=
  Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (by positivity)

theorem directPsiRowA_bound (n c : ℕ) :
    1 + c * (((n:ℝ)+1)^c * (((n:ℝ)+1)^c + 1)) ≤ (2:ℝ)^directPsiRowA n c :=
  (directPsiRowA_eq n c).symm.le

theorem directPsiRowArch (n c : ℕ) {aMax : ℝ} (ha : 0 ≤ aMax) :
    (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + 1)) ≤
      (2:ℝ)^(aMax + directPsiRowA n c) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),directPsiRowA_eq]
  have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ha
  calc
    _ ≤ (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + (2:ℝ)^aMax)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (by positivity)) (by positivity))
    _ = _ := by ring

theorem directPsiRowA_le (n c : ℕ) (hc : c ≤ n) :
    directPsiRowA n c ≤ (2*(c:ℝ)+3)*((n:ℝ)+1) := by
  apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
  rw [directPsiRowA_eq]
  have hn : (n:ℝ)+1 ≤ 2^(n+1) := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self : n+1 < 2^(n+1)))
  have h1 : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  have h2 : (1:ℝ) ≤ ((2:ℝ)^(n+1))^c := one_le_pow₀ h1
  have h3 := pow_le_pow_left₀ (by positivity) hn c
  have h4 : (c:ℝ) ≤ 2^(n+1) := (Nat.cast_le.mpr hc).trans ((le_add_of_nonneg_right zero_le_one).trans hn)
  have h5 : (1:ℝ) ≤ (2:ℝ)^(n+1) * (((2:ℝ)^(n+1))^c * ((2:ℝ)^(n+1))^c) :=
    one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le h2 h2)
  calc
    _ ≤ 1 + (2:ℝ)^(n+1) * (((2:ℝ)^(n+1))^c * (((2:ℝ)^(n+1))^c + ((2:ℝ)^(n+1))^c)) :=
      add_le_add le_rfl (mul_le_mul h4 (mul_le_mul h3 (add_le_add h3 h2)
        (by positivity) (by positivity)) (by positivity) (by positivity))
    _ ≤ ((2:ℝ)^(n+1))^(2*c+3) := by
      have h6 : (4:ℝ) ≤ ((2:ℝ)^(n+1))^2 := by
        have hz : (2:ℝ) ≤ 2^(n+1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero _)
        exact (by norm_num : (4:ℝ) = 2^2).le.trans (pow_le_pow_left₀ (by norm_num) hz 2)
      have ht := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans h5)
      rw [pow_add _ (2*c) 3,Nat.mul_comm 2 c,pow_mul _ c 2]
      nlinarith only [h5,ht]
    _ = _ := by
      rw [← pow_mul,← Real.rpow_natCast]
      push_cast
      rw [mul_comm ((n:ℝ)+1)]

#print axioms directPsiRowA_le
#print axioms directPsiRowArch
end
end Q484.Signed.Direct
