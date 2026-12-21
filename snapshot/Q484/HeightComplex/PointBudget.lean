import Mathlib

namespace Q484.Height
set_option maxHeartbeats 1800000

private theorem hpBudgetPow {a r S : ℝ} {n : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (h : a ≤ (2:ℝ)^r) (hn : (n:ℝ) ≤ S) :
    a^n ≤ (2:ℝ)^(r*S) := by
  refine (pow_le_pow_left₀ ha h n).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hn hr)

theorem hpPointBudget {D n J d m : ℕ} {r S L A B C η ρ Z E Y : ℝ}
    (hr : 64 ≤ r) (hs : 1 ≤ S) (hl : 1 ≤ L)
    (hD : (D:ℝ) ≤ S) (hn : (n:ℝ) ≤ S) (hJ : (J:ℝ) ≤ S) (hd : (d:ℝ) ≤ S)
    (ha : A ≤ S) (hb : 1 ≤ B) (hc : 1 ≤ C)
    (hρ : L⁻¹ ≤ ρ) (hη : L⁻¹ ≤ η)
    (hE : E ≤ S*r) (hY : S*r^3 ≤ Y)
    (hDb : (D:ℝ)+1 ≤ (2:ℝ)^r) (hBb : B ≤ (2:ℝ)^r)
    (hz : Z ≤ (2:ℝ)^r) (hm : 2*(m:ℝ)^2+1 ≤ (2:ℝ)^r) :
    let H := ⌈S*r^2⌉₊
    let bits := ⌈S*r^3⌉₊
    let ℓ := ⌈S*r^4*L⌉₊
    C * (2 * (ℓ:ℝ)) ≤ (2:ℝ)^r →
    4 * (ℓ:ℝ) + 1 ≤ (2:ℝ)^r →
    0 < ℓ ∧
    (((D:ℝ)+1)^n * Real.exp A) * B^D ≤ (2:ℝ)^H ∧
    8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ ∧
    (2 : ℝ)^H * (C * (2 * (ℓ:ℝ)))^J * (4 * (ℓ : ℝ) + 1)^d ≤ 2^bits ∧
    J + d < bits ∧ Z*(1/2:ℝ)^bits ≤ (2:ℝ)^(-E) ∧
    (2*(m:ℝ)^2+1)^d * 2^H ≤ (2:ℝ)^Y := by
  intro H bits ℓ hC hℓ
  have rp : 0 < r := by linarith
  have sp : 0 < S := by linarith
  have lp : 0 < L := by linarith
  have two : (0:ℝ) < 2 := by norm_num
  have hr1 : 1 ≤ r := by linarith
  have hrS : 1 ≤ S*r := one_le_mul_of_one_le_of_one_le hs hr1
  have h2 : 64*(S*r) ≤ S*r^2 := by nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ S*r by positivity)]
  have h3 : 64*(S*r^2) ≤ S*r^3 := by nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ S*r^2 by positivity)]
  have hH : S*r^2 ≤ (H:ℝ) := Nat.le_ceil _
  have hh : (H:ℝ) ≤ S*r^2+1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ S*r^2)).le
  have hbits : S*r^3 ≤ (bits:ℝ) := Nat.le_ceil _
  have hq : (bits:ℝ) ≤ 2*(S*r^3) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ S*r^3)]
  have hA : Real.exp A ≤ (2:ℝ)^(r*S) := by
    rw [Real.rpow_def_of_pos two]
    apply Real.exp_le_exp.mpr
    refine ha.trans ?_
    have hlg : 1 ≤ Real.log 2 * r := by nlinarith [Real.log_two_gt_d9]
    rw [← mul_assoc]
    exact le_mul_of_one_le_left sp.le hlg
  refine ⟨Nat.ceil_pos.mpr (by positivity), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (mul_le_mul (mul_le_mul (hpBudgetPow rp.le (by positivity) hDb hn) hA
      (by positivity) (by positivity)) (hpBudgetPow rp.le (by linarith) hBb hD)
      (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add two, ← Real.rpow_add two, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hρ' := lt_of_lt_of_le (inv_pos.mpr lp) hρ
    have hη' := lt_of_lt_of_le (inv_pos.mpr lp) hη
    calc
      _ ≤ 8 * ((2*(S*r^3)) / L⁻¹ + 2 * (2*(S*r^3)) / L⁻¹) := by gcongr
      _ = 48 * (S*r^3*L) := by rw [div_inv_eq_mul, div_inv_eq_mul]; ring
      _ ≤ r * (S*r^3*L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S*r^4*L := by ring
      _ ≤ _ := Nat.le_ceil _
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (hpBudgetPow rp.le (by positivity) hC hJ) (by positivity))
      (hpBudgetPow rp.le (by positivity) hℓ hd) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add two, ← Real.rpow_add two, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have h : (J:ℝ) + d < (bits:ℝ) := by linarith [le_mul_of_one_le_right sp.le hr1]
    exact_mod_cast h
  · refine (mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ (1/2:ℝ)^bits)).trans ?_
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two.le, ← Real.rpow_add two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [le_mul_of_one_le_left rp.le hs])
  · refine (mul_le_mul_of_nonneg_right (hpBudgetPow rp.le (by positivity) hm hd)
      (by positivity : 0 ≤ (2:ℝ)^H)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.Height
