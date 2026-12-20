import Q484.PositiveSection.LetterWindowPower
namespace Q484.JointCrystal
open Q484.PositiveSection Q484.Scales Filter
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem chainFinalHeights (e p e₀ r₀ M : ℕ) (H' H₀ G : ℝ)
    (h' : 0 ≤ H') (h₀ : 0 ≤ H₀) (hG : 0 ≤ G) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let N := m^e
    ∀ P : ℕ, P = ⌈R^31⌉₊^2 →
    H'*(1+Real.log N)+Real.log N ≤ R^132 ∧ H'*(1+Real.log N) ≤ R^132 ∧
    (e₀:ℝ)*Real.log p ≤ R^132 ∧ (r₀:ℝ)*Real.log N ≤ R^132 ∧
    M*(H₀*(1+Real.log N)+3*(P.choose 2:ℝ)*G) ≤ R^132 - Real.log N ∧ (M:ℝ) ≤ R := by
  have ev (x : ℝ) := smooth_top.eventually (eventually_ge_atTop x)
  filter_upwards [ev 6, ev e, ev M, ev H', ev H₀, ev G, ev ((e₀:ℝ)*Real.log p),
    ev r₀, letterLogSmooth, eventually_ge_atTop 1] with m hr he hm hh hh₀ hg hp hv hl hm₁
  intro R N P hP
  change 6 ≤ R at hr
  change (M:ℝ) ≤ R at hm
  change H' ≤ R at hh
  change H₀ ≤ R at hh₀
  change G ≤ R at hg
  change (r₀:ℝ) ≤ R at hv
  change (e:ℝ) ≤ R at he
  have h1 : 1 ≤ R := by linarith
  have hpos : 0 < R := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N from pow_pos (show 0 < m from hm₁) e))
  have hn : Real.log N ≤ R^2 := by
    unfold N
    rw [Nat.cast_pow, Real.log_pow, sq]
    exact mul_le_mul he hl (Real.log_nonneg (by exact_mod_cast hm₁)) hpos.le
  have hpc : (P:ℝ) ≤ R^63 := by
    rw [hP, Nat.cast_pow]
    have hc : (⌈R^31⌉₊:ℝ) ≤ 2*R^31 := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ R^31 by positivity), one_le_pow₀ h1 (n:=31)]
    calc
      _ ≤ (2*R^31)^2 := by gcongr
      _ = 4*R^62 := by ring
      _ ≤ R*R^62 := by gcongr; linarith
      _ = R^63 := by ring
  have hc : (P.choose 2:ℝ) ≤ R^126 := calc
    _ ≤ (P:ℝ)^2 := by exact_mod_cast Nat.choose_le_pow P 2
    _ ≤ (R^63)^2 := by gcongr
    _ = _ := by rw [← pow_mul]
  have hhx : 1 + Real.log N ≤ 2*R^126 := by
    linarith [one_le_pow₀ h1 (n:=126), pow_le_pow_right₀ h1 (by decide : 2 ≤ 126)]
  have hbound (x : ℝ) (hx : x ≤ R) : x*(1+Real.log N) ≤ 2*R^127 := calc
    _ ≤ R*(2*R^126) := mul_le_mul hx hhx (by positivity) hpos.le
    _ = _ := by rw [show 127 = 126+1 by decide, pow_succ]; ring
  have hcG : 3*(P.choose 2:ℝ)*G ≤ 3*R^127 := calc
    _ ≤ 3*R^126*R := by gcongr
    _ = _ := by rw [show 127 = 126+1 by decide, pow_succ]; ring
  have hMH : M*(H₀*(1+Real.log N)+3*(P.choose 2:ℝ)*G) ≤ 5*R^128 := calc
    _ ≤ R*(5*R^127) := mul_le_mul hm (by linarith only [hbound H₀ hh₀,hcG]) (by positivity) hpos.le
    _ = _ := by rw [show 128 = 127+1 by decide, pow_succ]; ring
  have hbig : 6*R^128 ≤ R^132 := calc
    _ ≤ R*R^128 := by gcongr
    _ = R^129 := by rw [pow_succ R 128, mul_comm]
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hx : R^127 ≤ R^128 := pow_le_pow_right₀ h1 (by decide)
  have hy : R^2 ≤ R^128 := pow_le_pow_right₀ h1 (by decide)
  have hsmall := hbound H' hh
  refine ⟨by linarith, by linarith, le_trans hp (le_self_pow₀ h1 (by decide)), ?_, by linarith, hm⟩
  have hz := hbound r₀ hv
  linarith [Nat.cast_nonneg (α:=ℝ) r₀]
end Q484.JointCrystal
#print axioms Q484.JointCrystal.chainFinalHeights

