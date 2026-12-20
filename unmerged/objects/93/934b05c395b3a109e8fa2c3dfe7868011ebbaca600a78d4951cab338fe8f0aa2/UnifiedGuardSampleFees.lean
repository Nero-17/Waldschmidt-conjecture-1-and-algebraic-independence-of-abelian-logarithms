import Q484.JointCrystal.Entry75JinSizes
namespace Q484.JointCrystal
open Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 2400000

theorem unifiedGuardSampleFees (S Z : ℝ) (a c : ℕ) (hS : 1 ≤ S) (hZ : 1 ≤ Z)
    (ha : 0 < a) (has : (a:ℝ) ≤ S) (hfac : (c:ℝ)*a*a ≤ Z*Real.log 2)
    (ball H Hbudget A logn g : ℝ)
    (hb : ball ≤ Z*Real.log 2) (hh : H ≤ Z*Real.log 2)
    (hhb : Hbudget ≤ Z) (hA : A ≤ Z)
    (hn : logn ≤ Z*Real.log 2) (hg : g ≤ Z*Real.log 2) :
    let height := logn + g
    let polyHeight := logn / Real.log 2
    let B := ⌈(ball + a*H)/Real.log 2⌉₊
    let Bp := ⌈(ball + a*height)/Real.log 2⌉₊
    ball + a*H ≤ B*Real.log 2 ∧ ball + a*height ≤ Bp*Real.log 2 ∧
    (B + Hbudget + Real.log ((a.factorial:ℝ)^c)/Real.log 2 + A)*Real.log 2 ≤
      8*Z*S*Real.log 2 ∧
    (Bp + (height/Real.log 2 + polyHeight))*Real.log 2 ≤ 8*Z*S*Real.log 2 := by
  intro height polyHeight B Bp
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hZ₀ : 0 ≤ Z := by linarith
  have hZS : Z ≤ Z*S := le_mul_of_one_le_right hZ₀ hS
  have hceil : ∀ x : ℝ, x ≤ 2*(Z*Real.log 2) →
      (⌈(ball + a*x)/Real.log 2⌉₊:ℝ) ≤ 4*Z*S := by
    intro x hx
    have hax := (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg a)).trans
      (mul_le_mul_of_nonneg_right has (by positivity))
    have hdiv : (ball + a*x)/Real.log 2 ≤ 3*Z*S := by
      apply (div_le_iff₀ h₂).mpr
      linarith [mul_le_mul_of_nonneg_right hZS h₂.le]
    have hpos : 0 ≤ 3*Z*S := by have : 0 ≤ S := by linarith; positivity
    exact (Nat.cast_le.mpr (Nat.ceil_mono hdiv)).trans
      ((Nat.ceil_lt_add_one hpos).le.trans (by linarith))
  have hB := hceil H (by linarith [mul_nonneg hZ₀ h₂.le])
  have hBp := hceil height (by unfold height; linarith)
  have hf : Real.log ((a.factorial:ℝ)^c)/Real.log 2 ≤ Z := by
    apply (div_le_iff₀ h₂).mpr
    rw [Real.log_pow]
    have hf₁ : (a.factorial:ℝ) ≤ (a:ℝ)^a := by exact_mod_cast Nat.factorial_le_pow a
    have hf₂ := Real.log_le_log (show (0:ℝ) < a.factorial by exact_mod_cast Nat.factorial_pos a) hf₁
    rw [Real.log_pow] at hf₂
    have hf₃ := Real.log_le_sub_one_of_pos (show (0:ℝ)<a by exact_mod_cast ha)
    rw [mul_assoc] at hfac
    exact (mul_le_mul_of_nonneg_left (hf₂.trans (mul_le_mul_of_nonneg_left
      (show Real.log a ≤ (a:ℝ) by linarith) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)).trans hfac
  refine ⟨(div_le_iff₀ h₂).mp (Nat.le_ceil _),(div_le_iff₀ h₂).mp (Nat.le_ceil _),?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by unfold B; linarith) h₂.le
  · have h₁ : height / Real.log 2 ≤ 2*Z := (div_le_iff₀ h₂).mpr (by unfold height; linarith)
    have h₂' : polyHeight ≤ Z := (div_le_iff₀ h₂).mpr hn
    exact mul_le_mul_of_nonneg_right (by unfold Bp; linarith) h₂.le
#print axioms unifiedGuardSampleFees
end Q484.JointCrystal
