import Q484.MovingCompare.OrbitPrimary
import Q484.Scales.TensorScale

namespace Q484.CompareFull
open Q484.Scales Q484.MovingCompare Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- Adapted from the private estimate in CompareFull.PrincipalError.
private theorem directRegisterProductError {n : ℕ} {L R B₀ A : ℝ}
    (hR : 8 ≤ R) (hL : R ≤ L) (hn : (n:ℝ) ≤ R)
    (hb : 0 ≤ B₀) (hb' : B₀ ≤ 2^L) (hA : L*R*R*R ≤ A) :
    let ε := (2:ℝ)^(-A)
    (n:ℝ)*ε*(B₀+ε)^(n-1) ≤ (2:ℝ)^(-2*(L*R*R)) := by
  intro ε
  have hr : 1 ≤ R := by linarith
  have hl : 1 ≤ L := hr.trans hL
  have hr0 : 0 < R := by linarith
  have hl0 : 0 < L := by linarith
  have h2 : (0:ℝ) < 2 := by norm_num
  have he : ε ≤ (2:ℝ)^L := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith only [hA, hl0, show 0 ≤ L*R*R*R by positivity])
  have hn' : (n:ℝ) ≤ (2:ℝ)^L := by
    have hnn : (n:ℝ) ≤ (2:ℝ)^n := by
      exact_mod_cast (show n ≤ 2^n from Nat.lt_two_pow_self.le)
    rw [← Real.rpow_natCast] at hnn
    exact hnn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hn.trans hL))
  have hs : B₀+ε ≤ (2:ℝ)^(L+L) := by
    refine (add_le_add hb' he).trans ?_
    rw [← mul_two, Real.rpow_add h2]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl) (by positivity)
  have he0 : 0 ≤ ε := Real.rpow_nonneg h2.le _
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hn' he0)
    (pow_le_pow_left₀ (add_nonneg hb he0) hs (n-1))
    (pow_nonneg (add_nonneg hb he0) _) (by positivity)).trans ?_
  unfold ε
  rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hn₁ : ((n-1:ℕ):ℝ) ≤ R := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hn
  have h₁ := le_mul_of_one_le_right hl0.le hr
  have h₂ := le_mul_of_one_le_right (show 0 ≤ L*R by positivity) hr
  linarith only [hA, h₁, h₂, hl0, mul_le_mul_of_nonneg_left hn₁ hl0.le,
    mul_le_mul_of_nonneg_left hR (show 0 ≤ L*R*R by positivity)]

theorem directRegisterError {m D d₀ n : ℕ} {R T : ℝ}
    (hm : 1 ≤ (m:ℝ)) (hR : 8 ≤ R) (hn : (n:ℝ) ≤ R)
    (hd : 45 ≤ d₀) (hT : (d₀:ℝ)+3 ≤ T) :
    let ε := (2:ℝ)^(-((m:ℝ)*R^T))
    let Z₀ := (2:ℝ)^((m:ℝ)*R^45)
    (n:ℝ)*ε*(Z₀+ε)^(n-1) ≤
      (1/2:ℝ)^(⌈precision 0 m D*R^((d₀+2:ℕ):ℝ)⌉₊/8) := by
  intro ε Z₀
  have hr : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  let L := (m:ℝ)*R^d₀
  have hL : R ≤ L := (le_self_pow₀ hr (show d₀ ≠ 0 by omega)).trans
    (le_mul_of_one_le_left (by positivity) hm)
  have hb : Z₀ ≤ (2:ℝ)^L := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hd) (Nat.cast_nonneg _))
  have ha : L*R*R*R ≤ (m:ℝ)*R^T := by
    calc
      _ = (m:ℝ)*R^(d₀+3) := by unfold L; ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr
          (by push_cast; exact hT)) (Nat.cast_nonneg _)
  refine (directRegisterProductError hR hL hn (show 0 ≤ Z₀ by unfold Z₀; positivity) hb ha).trans ?_
  have h1 : 1 ≤ L*R*R := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hr.trans hL) hr) hr
  have he : precision 0 m D*R^((d₀+2:ℕ):ℝ) = L*R*R := by
    simp only [precision, mul_zero, Real.rpow_zero, mul_one, Real.rpow_natCast]
    unfold L
    ring
  rw [he, one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ L*R*R by linarith)
  have hdiv : ((⌈L*R*R⌉₊/8:ℕ):ℝ) ≤ (⌈L*R*R⌉₊:ℝ) := by
    exact_mod_cast Nat.div_le_self ⌈L*R*R⌉₊ 8
  linarith
#print axioms directRegisterError
end Q484.CompareFull
