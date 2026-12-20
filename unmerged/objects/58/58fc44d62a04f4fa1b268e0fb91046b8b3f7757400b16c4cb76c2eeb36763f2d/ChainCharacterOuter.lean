import Q484.Readout.LetterJetErrorPower

namespace Q484.JointCrystal
open Q484.Scales Filter

theorem chainCharacterOuter {m D : ℕ → ℕ} (h : PaperScale m D)
    (d deg : ℕ) (amp : ℝ) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈(m j : ℝ) * R ^ (d+1)⌉₊
      (M:ℝ) ≤ R^(d+1) * m j + 1 ∧
      ∀ e : ℕ, d+2 ≤ e →
        ((deg*(M+1):ℕ):ℝ) ≤ (m j:ℝ)*R^e ∧ amp*M ≤ (m j:ℝ)*R^e := by
  filter_upwards [(smooth_top.comp h.m_top).eventually
    (eventually_ge_atTop (3*((deg:ℝ)+|amp|)+1)), h.m_top.eventually
    (eventually_ge_atTop 1)] with j hr hm
  intro R M
  have hR : 3*((deg:ℝ)+|amp|)+1 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith [abs_nonneg amp,Nat.cast_nonneg (α:=ℝ) deg]
  have hm1 : (1:ℝ) ≤ m j := by exact_mod_cast hm
  have hx : 1 ≤ (m j:ℝ)*R^(d+1) :=
    one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hr1)
  have hc : (M:ℝ) ≤ (m j:ℝ)*R^(d+1)+1 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans hx)).le
  refine ⟨by rw [mul_comm]; exact hc, fun e he => ?_⟩
  have hub : ((deg:ℝ)+|amp|)*((M:ℝ)+1) ≤ (m j:ℝ)*R^e := by
    calc
      _ ≤ ((deg:ℝ)+|amp|)*(3*((m j:ℝ)*R^(d+1))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (m j:ℝ)*R^(d+1)*(3*((deg:ℝ)+|amp|)) := by ring
      _ ≤ (m j:ℝ)*R^(d+1)*R := mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hx)
      _ ≤ (m j:ℝ)*R^e := by
        rw [mul_assoc, ← pow_succ]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 he) (by positivity)
  constructor
  · push_cast
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg amp))
      (by positivity)) hub
  · exact le_trans (mul_le_mul ((le_abs_self amp).trans
      (le_add_of_nonneg_left (Nat.cast_nonneg deg))) (by linarith) (by positivity) (by positivity)) hub

end Q484.JointCrystal
#print axioms Q484.JointCrystal.chainCharacterOuter
