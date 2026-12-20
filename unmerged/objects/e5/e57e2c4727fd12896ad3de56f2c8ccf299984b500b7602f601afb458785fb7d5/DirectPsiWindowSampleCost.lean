import Q484.SignedFull.DirectPsiRowCountScale
import Q484.SignedFull.DirectPsiRowM
namespace Q484.Signed.Direct
open Q484.Scales Filter
set_option maxHeartbeats 600000

theorem psiWindowSampleCostOfLE {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C) {a : ℕ} (ha : 125 ≤ a) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    C*(1+Real.log N+((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ))+Real.log N ≤ R^a := by
  filter_upwards [scale.m_top.eventually psiRow_log,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (2*(r:ℝ))),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (18*C+1))]
    with i hl hr hc
  intro m N R
  have hr' : 2*(r:ℝ) ≤ R := hr
  have hc' : 18*C+1 ≤ R := hc
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 ≤ R := by linarith
  have hn : Real.log N ≤ R^124 := by
    unfold N
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ 2*(r:ℝ)*R := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ R*R := mul_le_mul_of_nonneg_right hr' h0
      _ ≤ R^124 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)
  have ht : (⌈R^31⌉₊:ℝ) ≤ 2*R^31 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ R^31),(one_le_pow₀ h1 : 1 ≤ R^31)]
  have hb : ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ) ≤ 16*R^124 := by
    refine (Nat.cast_le.mpr (Nat.choose_le_pow (⌈R^31⌉₊^2) 2) :
      ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ) ≤ (((⌈R^31⌉₊^2)^2:ℕ):ℝ)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow]
    calc
      _ ≤ ((2*R^31)^2)^2 := pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) ht 2) 2
      _ = 16*R^124 := by ring
  calc
    _ ≤ C*(18*R^124)+R^124 := add_le_add (mul_le_mul_of_nonneg_left
      (by linarith only [hb,hn,(one_le_pow₀ h1 : 1 ≤ R^124)]) hC) hn
    _ = (18*C+1)*R^124 := by ring
    _ ≤ R*R^124 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = R^125 := by rw [pow_succ R 124, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ h1 ha

theorem psiWindowSampleCost {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (r : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    C*(1+Real.log N+((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ))+Real.log N ≤ R^140 :=
  psiWindowSampleCostOfLE scale r C hC (by decide)
#print axioms psiWindowSampleCost
end Q484.Signed.Direct
