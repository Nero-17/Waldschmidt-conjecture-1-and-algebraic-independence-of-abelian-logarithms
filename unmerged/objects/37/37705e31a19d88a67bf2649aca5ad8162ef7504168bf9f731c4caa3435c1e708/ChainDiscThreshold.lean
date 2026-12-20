import Q484.PositiveSection.LetterDisc
import Q484.SingleCrystal.ChainFinalBudget
namespace Q484.JointCrystal
open Q484.Division Q484.Local Q484.PositiveSection Filter

theorem chainDiscThreshold {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (k e : ℕ) :
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] (C : ℝ), C ≤ (m j : ℝ) →
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ C * ((m j ^ k : ℕ) : ℝ)^e →
      ballThreshold F ≤ (m j : ℝ) := by
  filter_upwards [hm.eventually (letterDisc 1 (k*e+1))] with j h
  intro F _ _ C hC hf
  apply h F
  refine hf.trans ?_
  rw [one_mul, pow_succ, pow_mul, Nat.cast_pow, mul_comm C]
  exact mul_le_mul_of_nonneg_left hC (by positivity)

theorem chainDiscBudget {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (k e : ℕ) :
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] (C : ℝ), C ≤ (m j : ℝ) →
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ C * ((m j ^ k : ℕ) : ℝ)^e →
      ∀ (R : ℝ), 1 ≤ R → ∀ exponent : ℕ, ballThreshold F ≤ (m j:ℝ) * R^(exponent+6) := by
  filter_upwards [chainDiscThreshold hm k e] with j h
  intro F _ _ C hc hf R hr exponent
  exact (h F C hc hf).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hr))

theorem chainDiscTower {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (F : ℕ → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)] (k e : ℕ)
    (field : ∃ C : ℝ, ∀ᶠ j in atTop, 0 < m j ∧ C ≤ (m j:ℝ) ∧
      (Module.finrank ℚ (F j) : ℝ) + rootDiscr (F j) ≤ C * ((m j ^ k : ℕ) : ℝ)^e ∧
      Real.logb 2 (Module.finrank ℚ (F j) : ℝ) +
        Real.logb 2 |(NumberField.discr (F j) : ℝ)| / (Module.finrank ℚ (F j) : ℝ) ≤
        ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m j : ℝ)) :
    ∀ᶠ j in atTop, ballThreshold (F j) ≤ (m j:ℝ) := by
  obtain ⟨C,hC⟩ := field
  filter_upwards [chainDiscThreshold hm k e,hC] with j h hj
  exact h (F j) C hj.2.1 hj.2.2.1

#print axioms chainDiscTower
#print axioms chainDiscBudget
end Q484.JointCrystal
