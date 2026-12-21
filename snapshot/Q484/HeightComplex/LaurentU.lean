import Q484.HeightComplex.FamilyPoint

namespace Q484.Height
open Filter Q484.Scales
set_option maxHeartbeats 2200000

theorem hpLaurentU (n p c b : ℕ) (C : ℝ) (hC : 0 ≤ C) (hb : c+3 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ {r W : ℝ},
    let R := smoothR m
    (R^c)⁻¹ ≤ r → 1 ≤ W → W ≤ (m:ℝ)^p →
    let L := ⌊(m:ℝ)*R^b⌋₊
    let U := (2:ℝ)^(L-1)
    let M := ⌈(m:ℝ)*R^(b+2)⌉₊
    1 ≤ U ∧ 2 + (n:ℝ) ≤ (2:ℝ)^L ∧ 2*U ≤ (2:ℝ)^L ∧
    (n+4)*L + ⌈(m:ℝ)*R^b⌉₊ + 1 ≤ M ∧
    (∀ a : ℝ, a ≤ C → a * Real.exp (C*m/r) ≤ U) ∧
    Real.exp ((m:ℝ)*C*(R^c+Real.log W)) ≤ U ∧
    8*(m:ℝ)*C*R^c ≤ (M:ℝ) := by
  filter_upwards [eventually_ge_atTop 1, Q484.PositiveSection.letterLogSmooth,
    smooth_top.eventually (eventually_ge_atTop (8*(C+1)*((p:ℝ)+1))),
    smooth_top.eventually (eventually_ge_atTop (2*((n:ℝ)+4)))]
    with m hm hlog hbig hnum
  intro r W R hr hw hW L U M
  have hrn : 2*((n:ℝ)+4) ≤ R := hnum
  have hrb : 8*(C+1)*((p:ℝ)+1) ≤ R := hbig
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have rp : 0 < R := by linarith
  have hL : (m:ℝ)*R^b < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hLR : R < (L:ℝ)+1 := by
    refine lt_of_le_of_lt ?_ hL
    simpa only [pow_one] using
      (pow_le_pow_right₀ hR (by omega : 1 ≤ b)).trans (le_mul_of_one_le_left (show 0 ≤ R^b by positivity) hm')
  have hpos : 1 ≤ L := by
    have : (1:ℝ) ≤ L := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast this
  have heq (k : ℕ) : (2:ℝ)^k = Real.exp (Real.log 2 * (k:ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  let T := (m:ℝ)*R^(c+1)
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hR)
  have ht0 : 0 ≤ T := by linarith
  have ht' : (m:ℝ)*R^c ≤ T :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega : c ≤ c+1)) (by positivity)
  have htR : T*R ≤ (m:ℝ)*R^b := by
    unfold T
    rw [mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)
  have hcost : T*(8*(C+1)*((p:ℝ)+1)) ≤ (m:ℝ)*R^b :=
    (mul_le_mul_of_nonneg_left hrb ht0).trans htR
  have hcost' : 8*(T*C) ≤ (m:ℝ)*R^b := by
    have hh : 8*C ≤ 8*(C+1)*((p:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α:=ℝ) p]
    linarith [mul_le_mul_of_nonneg_left hh ht0]
  have hU : (m:ℝ)*R^b / 4 ≤ Real.log 2 * ((L-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
    have hlow : R ≤ (m:ℝ)*R^b := (le_mul_of_one_le_left rp.le ht).trans htR
    have hh : 4 ≤ (m:ℝ)*R^b := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hl' : 0 ≤ (L:ℝ)-1 := by linarith
    linarith [mul_le_mul_of_nonneg_right hhalf hl']
  refine ⟨one_le_pow₀ (by norm_num), ?_, ?_, family_point_truncation (b:=b) (L:=L) (n:=n) hm (by
      change (n:ℝ)+4 ≤ R
      linarith [Nat.cast_nonneg (α:=ℝ) n]) (Nat.floor_le (by positivity)), ?_, ?_, ?_⟩
  · rw [heq]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α:=ℝ) L)]
  · unfold U
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
  · intro a ha
    refine (mul_le_mul_of_nonneg_right (ha.trans (by linarith [Real.add_one_le_exp C] :
      C ≤ Real.exp C)) (Real.exp_pos _).le).trans ?_
    unfold U
    rw [← Real.exp_add, heq, Real.exp_le_exp]
    have hdiv : C*m/r ≤ T*C := by
      calc
        _ ≤ C*m/(R^c)⁻¹ := div_le_div_of_nonneg_left (by positivity) (by positivity) hr
        _ = (m:ℝ)*R^c*C := by rw [div_inv_eq_mul]; ring
        _ ≤ T*C := mul_le_mul_of_nonneg_right ht' hC
    linarith [le_mul_of_one_le_left hC ht]
  · unfold U
    rw [heq, Real.exp_le_exp]
    have hlogW : Real.log W ≤ (p:ℝ)*R := by
      refine (Real.log_le_log (by linarith) hW).trans ?_
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    have ha : R^c+Real.log W ≤ R^(c+1)*((p:ℝ)+1) := by
      have h1 : R ≤ R^(c+1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hR (by omega : 1 ≤ c+1)
      linarith [pow_le_pow_right₀ hR (by omega : c ≤ c+1),
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) p)]
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (m:ℝ)*C)).trans ?_
    have hh : T*(8*C*((p:ℝ)+1)) ≤ (m:ℝ)*R^b :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith : 8*C ≤ 8*(C+1))
        (by positivity : 0 ≤ (p:ℝ)+1)) ht0).trans hcost
    unfold T at hh
    linarith [show 0 ≤ (m:ℝ)*R^b by positivity]
  · refine le_trans ?_ (Nat.le_ceil _)
    calc
      _ = 8*((m:ℝ)*R^c*C) := by ring
      _ ≤ 8*(T*C) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' hC) (by norm_num)
      _ ≤ (m:ℝ)*R^b := hcost'
      _ ≤ (m:ℝ)*R^(b+2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)

end Q484.Height
