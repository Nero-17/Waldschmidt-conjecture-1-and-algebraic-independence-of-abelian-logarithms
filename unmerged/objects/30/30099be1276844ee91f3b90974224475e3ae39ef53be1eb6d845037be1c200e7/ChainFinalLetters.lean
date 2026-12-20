import Q484.SingleCrystal.ChainFinalBudget
import Q484.PositiveSection.LetterWindowPower
namespace Q484.JointCrystal
open Q484.PositiveSection Q484.AddChange Q484.Scales Filter
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem chainFinalLetters (j d k w a b n m₀ u C d₀ : ℕ) (hC : j+1 ≤ C) (hd : d₀+2 ≤ C)
    {M₁ A F : ℝ} (hM : 1 ≤ M₁) (hA : 0 ≤ A) (hF : 0 ≤ F) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let J := m * ⌈R⌉₊^j
    let cut := ⌈(m:ℝ)*R^(d₀+1)⌉₊
    let D := d * (cut+1)
    let bits := D * (k + w * ⌈Real.logb 2 R⌉₊) + 1 + cut/2 + 1
    let B := Real.exp (A*cut)
    let r := 1/R^u
    ∀ (P M : ℕ) (δ X T : ℝ), P = ⌈R^31⌉₊^2 → (M:ℝ) ≤ R → 0 ≤ δ → δ ≤ F*cut →
      X ≤ R^132 → T ≤ m →
    let H := letterCost bits D a b J n k m₀ B δ r M₁ (R^132) (R^132)
    let aMax := (letterArchCost D J bits n k m₀ B δ r M₁ + ((D:ℝ)+J*m₀)*X)/Real.log 2
    0 ≤ H ∧ ∃ B₀ : ℕ, T + P * (M * H) ≤ B₀ * Real.log 2 ∧
      aMax ≤ m * R^(C+132+72) ∧ (B₀:ℝ) ≤ m * R^(C+132+72) ∧
      M * (2 * H / Real.log 2) ≤ m * R^(C+132+72) := by
  filter_upwards [letterJetPower j C hC, letterCostSmooth d k w a b n m₀ u 0 C
    (zero_le_one : (0:ℝ) ≤ 1) hM hA hF, eventually_ge_atTop 1,
    smooth_top.eventually (eventually_ge_atTop 4)] with m hj hs hm hr
  intro R J cut D bits B r P M δ X T hP hM' hδ hδ' hx ht H aMax
  change 4 ≤ R at hr
  have h1 : 1 ≤ R := by linarith
  have h2 : 2 ≤ R := by linarith
  have hpos : 0 < R := by linarith
  have hr₀ : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have low := letterArchCost_le_letterCost bits D a b J n k m₀ B δ r M₁ (R^132) (R^132)
    0 (by positivity) (by positivity)
  rw [mul_zero, add_zero] at low
  have hH : 0 ≤ H := (letterArchCost_nonneg D J bits n k m₀ B δ r M₁ hB hr₀ hr₁ hM).trans low
  have hcost : letterCost bits D a b J n k m₀ B δ r M₁ 1 1 ≤ (m:ℝ)*R^(C+4) := by
    simpa only [pow_zero, Nat.cast_one, Real.log_one, add_zero, mul_one] using
      hs cut J δ (letterCeil hm h2 _ C hd) hj hδ hδ'
  have hmain := (letterCostEnlarge bits D a b J n k m₀ B δ r M₁ (R^132) (R^132) (R^132)
    hB hr₀ hr₁ hM (one_le_pow₀ h1) le_rfl le_rfl).trans
      (mul_le_mul_of_nonneg_left hcost (by positivity))
  refine ⟨hH, chainBudgetRound hm hr hP hM' hH
    (letterArchCost_le_letterCost bits D a b J n k m₀ B δ r M₁ _ _ X (by positivity) hx)
    (ht.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1))) (hmain.trans ?_)⟩
  rw [mul_left_comm, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (Nat.cast_nonneg _)
end Q484.JointCrystal
#print axioms Q484.JointCrystal.chainFinalLetters

