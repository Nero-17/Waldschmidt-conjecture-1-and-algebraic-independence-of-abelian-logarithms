import Q484.TraceNext.PaperSlice
import Q484.HeightFull.ChosenSampledPriced
namespace Q484.HeightGrid.Direct
open Q484.Smooth Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Scales Filter Q484.General Q484.Quant Q484.MovingCompare
set_option maxHeartbeats 12500000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
open Q484.Signed.Direct

theorem eventual_grid_fixed {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k d₀ : ℕ} (hpositive : 0 < exponent d₀ k) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ i in atTop, Real.logb 2 (gridDenominator row col r f a:ℝ) ≤
      (seq i:ℝ)*(Δ i:ℝ)^(2*exponent d₀ k)*(smoothR (seq i))^b := by
  filter_upwards [(tendsto_natCast_atTop_atTop.comp scale.m_top).eventually
    (eventually_ge_atTop (Real.logb 2 (gridDenominator row col r f a:ℝ))),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hm hd hr
  change Real.logb 2 (gridDenominator row col r f a:ℝ) ≤ (seq i:ℝ) at hm
  change 1 ≤ smoothR (seq i) at hr
  exact (hm.trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hd) (mul_nonneg (by norm_num) hpositive.le)))).trans
      (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.one_le_rpow hr hb))

open Real
private theorem factor_slice_power {k : ℕ} (hk : 2 ≤ k) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ m : ℕ in atTop, ((⌈X m^3⌉₊^k:ℕ):ℝ) * C * X m ≤ (auxU k m:ℝ)/2 := by
  have hx : Tendsto X atTop atTop := by
    have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (a * log 2))] with m hm
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hm
  filter_upwards [hx.eventually (eventually_ge_atTop 2),
    hx.eventually (eventually_ge_atTop (2*C))] with m h₂ hc
  have h1 : 1 ≤ X m := by linarith
  have h0 : 0 ≤ X m := by linarith
  have hb : (⌈X m^3⌉₊:ℝ) ≤ X m^4 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ X m^3)).le.trans ?_
    calc
      _ ≤ X m^3 + X m^3 := add_le_add le_rfl (one_le_pow₀ h1)
      _ = X m^3 * 2 := (mul_two _).symm
      _ ≤ X m^3 * X m := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = X m^4 := (pow_succ _ 3).symm
  rw [Nat.cast_pow, le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  calc
    _ = (⌈X m^3⌉₊:ℝ)^k * (2*C) * X m := by ring
    _ ≤ (X m^4)^k * X m * X m :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) hb k)
        hc (by positivity) (by positivity)) h0
    _ = X m^(4*k+2) := by rw [← pow_mul, pow_add, pow_two, mul_assoc]
    _ ≤ X m^(10*k) := pow_le_pow_right₀ h1 (by omega)
    _ ≤ _ := Nat.le_ceil _


theorem eventual_grid_factors {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k : ℕ} (hk : 2 ≤ k) (d bound : ℕ) :
    ∀ᶠ i in atTop, let m := seq i
    ∀ {n len : ℕ}, n ≤ d^k*⌈(X m)^3⌉₊^k*gridS k m → len ≤ bound →
      ((3+(len+1)*n:ℕ):ℝ) ≤ (auxU k m:ℝ) := by
  let C := ((bound:ℝ)+1)*(d:ℝ)^k*k
  filter_upwards [scale.grid_dyadic (by omega : 0 < k),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (eventually_ge_atTop 1),
    ((U_top (by omega : 0 < k)).comp scale.m_top).eventually (eventually_ge_atTop 6),
    scale.m_top.eventually (factor_slice_power hk C (by unfold C; positivity))] with i dy hr hm hu width
  intro m n len hn hl
  have hh : (2:ℝ)^(gridS k m) ≤ (m:ℝ)^k :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (show 1 ≤ smoothR m from hr) (n := 20))).trans dy.2
  have hm₀ : 0 < m := hm
  have hs := Real.log_le_log (by positivity) hh
  rw [Real.log_pow, Real.log_pow] at hs
  have hs' : (gridS k m:ℝ) ≤ (k:ℝ)*X m := by
    change _ ≤ _ * (Real.log (m:ℝ) / Real.log 2)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hs
  have h6 : (6:ℝ) ≤ auxU k m := by exact_mod_cast (show 6 ≤ auxU k m from hu)
  have he : (((len+1)*n:ℕ):ℝ) ≤ (auxU k m:ℝ)/2 := by
    refine (Nat.cast_le.mpr (Nat.mul_le_mul (Nat.add_le_add_right hl 1) hn)).trans ?_
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' (by positivity)) (by positivity)).trans ?_
    convert width using 1
    unfold C m
    push_cast
    ring
  rw [Nat.cast_add,Nat.cast_ofNat]
  linarith only [he,h6]

theorem eventual_grid_product {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k : ℕ} (hk : 2 ≤ k) (d bound : ℕ) :
    ∀ᶠ i in atTop, let m := seq i
    ∀ {n len : ℕ}, n ≤ d^k*⌈(X m)^3⌉₊^k*gridS k m → len ≤ bound →
      ((len:ℝ)+1)*((n:ℝ)+2) ≤ (auxU k m:ℝ) := by
  filter_upwards [eventual_grid_factors scale hk d (3*(bound+1)),
    ((U_top (by omega : 0 < k)).comp scale.m_top).eventually (eventually_ge_atTop (2*(bound+1)))] with i hf hu
  intro m n len hn hl
  by_cases h : n = 0
  · subst n
    have hh : 2*(len+1) ≤ auxU k m := (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hl)).trans hu
    rw [Nat.cast_zero,zero_add,mul_comm]
    exact_mod_cast hh
  have hh := hf hn (le_refl (3*(bound+1)))
  push_cast at hh
  have hl' : (len:ℝ) ≤ bound := by exact_mod_cast hl
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
  change _ ≤ (auxU k m:ℝ) at hh
  nlinarith [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg bound : (0:ℝ) ≤ bound)]

#print axioms eventual_grid_product
#print axioms eventual_grid_fixed
#print axioms eventual_grid_factors
end
end Q484.HeightGrid.Direct
