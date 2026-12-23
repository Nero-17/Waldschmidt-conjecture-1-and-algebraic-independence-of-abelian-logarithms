import Q484.Scales.PhysicalLimit

namespace Q484.Unnumbered20
open Q484.Scales Filter

set_option maxHeartbeats 2400000 in
private theorem u29_precision_arithmetic (U k b : ℕ) (hu : 1024 ≤ U) (hk : 1 ≤ k)
    (hb : k * U^381 ≤ b) (s : ℕ) (hs : s ≤ U) :
    let t := U^100
    let m := 2*k + 5*U + 6
    let r := (s+2)*m + 5*U + 2
    let H₀ := t*(r+1)
    16*(k+5*U+10+(s+2)*(m+1)+U^2+H₀+U^380+10) ≤ b ∧
      U^380+2*t+k+r*t+3 ≤ b/4 := by
  intro t m r H₀
  have h1 : 1 ≤ U := by omega
  have hku : k ≤ k*U := Nat.le_mul_of_pos_right _ h1
  have huk : U ≤ k*U := Nat.le_mul_of_pos_left _ hk
  have hm : m+1 ≤ 8*(k*U) := by unfold m; omega
  have hsm : (s+2)*(m+1) ≤ 16*(k*U^2) := by
    calc
      _ ≤ (2*U)*(8*(k*U)) := Nat.mul_le_mul (by omega) hm
      _ = _ := by ring
  have hu2 : U ≤ U^2 := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ h1 (show 1 ≤ (2 : ℕ) by decide))
  have hu2k : U^2 ≤ k*U^2 := Nat.le_mul_of_pos_left _ hk
  have hr : r+1 ≤ 22*(k*U^2) := by
    have hle : (s+2)*m ≤ 16*(k*U^2) :=
      (Nat.mul_le_mul_left (s+2) (Nat.le_succ m)).trans hsm
    unfold r
    omega
  have hH : H₀ ≤ 22*(k*U^380) := by
    calc
      _ ≤ U^100 * (22*(k*U^2)) := Nat.mul_le_mul_left _ hr
      _ = 22*(k*U^(100+2)) := by rw [pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pow_le_pow_right₀ h1 (by decide)))
  have hsmall : k*U^2 ≤ k*U^380 :=
    Nat.mul_le_mul_left _ (pow_le_pow_right₀ h1 (by decide))
  have hk2 : k ≤ k*U^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hbig : U^380 ≤ k*U^380 := Nat.le_mul_of_pos_left _ hk
  have ht : t ≤ U^380 := pow_le_pow_right₀ h1 (show 100 ≤ (380 : ℕ) by decide)
  have hcap : 1024*(k*U^380) ≤ b := by
    apply le_trans (Nat.mul_le_mul_right (k*U^380) hu)
    rw [show U*(k*U^380) = k*U^381 by rw [show (381 : ℕ) = 380 + 1 by decide, pow_succ U 380]; ac_rfl]
    exact hb
  have he : H₀ = r*t + t := by unfold H₀; rw [mul_add,mul_one,mul_comm t r]
  constructor <;> omega

/-- Use the same fixed lift-height exponent before choosing the stage or station count. -/
theorem u29_paper_precision_budget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
      let U := auxU k₀ (seq j)
      let k := (seq j)^C₀
      let b := 2^U
      let t := U^100
      ∀ s : ℕ, s ≤ U →
        let m := 2*k + 5*U + 6
        let r := (s+2)*m + 5*U + 2
        let H₀ := t*(r+1)
        16*(k+5*U+10+(s+2)*(m+1)+U^2+H₀+U^380+10) ≤ b ∧
          U^380+2*t+k+r*t+3 ≤ b/4 := by
  filter_upwards [scale.physical_limit hk₀, scale.m_top.eventually (grid_size hk₀ (C₀+2)),
    scale.m_top.eventually (eventually_ge_atTop 1)] with j phys grid hj
  let U := auxU k₀ (seq j)
  have hu : 1024 ≤ U := phys.1
  have hm := phys.2.1
  have hsq : seq j ≤ (seq j)^2 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hj (show 1 ≤ (2 : ℕ) by decide))
  have hpow : U^381 ≤ (seq j)^2 :=
    (pow_le_pow_right₀ (show 1 ≤ U by omega) (show 381 ≤ (500 : ℕ) by decide)).trans
      (hm.trans hsq)
  rw [pow_add] at grid
  exact u29_precision_arithmetic U ((seq j)^C₀) (2^U) hu (one_le_pow₀ hj)
    ((Nat.mul_le_mul_left _ hpow).trans grid)

#print axioms u29_paper_precision_budget
end Q484.Unnumbered20
