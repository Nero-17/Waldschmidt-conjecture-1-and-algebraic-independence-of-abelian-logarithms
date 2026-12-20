import Q484.Scales.PaperDefs
namespace Q484.CompareFull
open Q484.Scales
set_option maxHeartbeats 1200000

private theorem rawEpsilonExponent (m d₀ regs : ℕ) (R T : ℝ) (hm : 1 ≤ m)
    (hr : 8 ≤ R) (hregs : regs ≤ ⌈R⌉₊^2) (hT : 49 ≤ T) (ht : (d₀:ℝ)+3 ≤ T) :
    (regs:ℝ) + -((m:ℝ)*R^T) + ((m:ℝ)*R^45+1)*((regs-1:ℕ):ℝ) ≤
      -((⌈(m:ℝ)*R^(d₀+2)⌉₊/8 : ℕ):ℝ) := by
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hreg : (regs:ℝ) ≤ 4*R^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ R by linarith)
    have h' : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith
    have e := Nat.cast_le (α:=ℝ) |>.mpr hregs
    rw [Nat.cast_pow] at e
    exact e.trans ((pow_le_pow_left₀ (by positivity) h' 2).trans_eq (by ring))
  have hs := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le regs 1)).trans hreg
  have hz : 1 ≤ (m:ℝ)*R^45 := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ h1)
  have hlarge : 64*((m:ℝ)*R^47) ≤ (m:ℝ)*R^T := by
    have he : 64 ≤ R^2 := by nlinarith
    calc
      _ ≤ R^2*((m:ℝ)*R^47) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = (m:ℝ)*R^49 := by ring
      _ ≤ _ := by rw [← Real.rpow_natCast R 49]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num; exact hT)) (by positivity)
  have hceil : ((⌈(m:ℝ)*R^(d₀+2)⌉₊/8 : ℕ):ℝ) ≤ (m:ℝ)*R^(d₀+2) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*R^(d₀+2) by positivity)
    have h' : 1 ≤ (m:ℝ)*R^(d₀+2) := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ h1)
    have h'' := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_mul_le_self ⌈(m:ℝ)*R^(d₀+2)⌉₊ 8)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h''
    linarith
  have hd : 8*((m:ℝ)*R^(d₀+2)) ≤ (m:ℝ)*R^T := by
    calc
      _ ≤ R*((m:ℝ)*R^(d₀+2)) := mul_le_mul_of_nonneg_right hr (by positivity)
      _ = (m:ℝ)*R^(d₀+3) := by rw [pow_succ R (d₀+2)]; ring
      _ ≤ _ := by rw [← Real.rpow_natCast R (d₀+3)]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; exact ht)) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ (m:ℝ)*R^45+1 by positivity)
  have haux := mul_le_mul_of_nonneg_right hz (show 0 ≤ R^2 by positivity)
  linarith only [hmul,haux,hreg,hlarge,hceil,hd,show 0 ≤ (m:ℝ)*R^47 by positivity]

theorem chosenRawEpsilon (m D d₀ regs : ℕ) (T : ℝ) (hm : 1 ≤ m)
    (hr : 8 ≤ smoothR m) (hregs : regs ≤ ⌈smoothR m⌉₊^2)
    (hT : 49 ≤ T) (ht : (d₀:ℝ)+3 ≤ T) :
    let R := smoothR m
    let ε := (2:ℝ)^(-((m:ℝ)*R^T))
    let Z₀ := (2:ℝ)^((m:ℝ)*R^45)
    (regs:ℝ)*ε*(Z₀+ε)^(regs-1) ≤
      (1/2:ℝ)^(⌈precision 0 m D*R^((d₀+2:ℕ):ℝ)⌉₊/8) := by
  intro R ε Z₀
  have h0 : 0 < R := smoothR_pos _
  have hz : ε ≤ Z₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  have hreg : (regs:ℝ) ≤ (2:ℝ)^(regs:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n:=regs)).le
  have hsum : Z₀+ε ≤ (2:ℝ)^((m:ℝ)*R^45+1) := by
    rw [Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    unfold Z₀ at *
    linarith
  have he : 0 ≤ ε := by unfold ε; positivity
  have hz' : 0 ≤ Z₀ := by unfold Z₀; positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hreg he)
    (pow_le_pow_left₀ (add_nonneg hz' he) hsum (regs-1)) (by positivity) (by positivity)).trans ?_
  unfold ε precision
  rw [mul_zero,Real.rpow_zero,mul_one,Real.rpow_natCast,one_div,inv_pow,
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ)<2),
    ← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  rw [← Real.rpow_natCast (2:ℝ) (⌈(m:ℝ)*R^(d₀+2)⌉₊/8),← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (rawEpsilonExponent m d₀ regs R T hm hr hregs hT ht)
#print axioms chosenRawEpsilon
end Q484.CompareFull
