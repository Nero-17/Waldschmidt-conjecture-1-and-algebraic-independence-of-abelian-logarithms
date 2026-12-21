import JU27ExceptionalLimit
import JU27LargeActual
import JU27Growth

namespace Q484.U27Actual
open Filter

theorem denseSampleVanishing :
    ∀ᶠ m : ℕ in atTop,
      let k := ⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊
      let H := (2 : ℕ)^k - 1
      let B := ⌊(m : ℝ) ^ (9/10 : ℝ)⌋₊
      let W := Finset.Ico (0 : ℤ) (m : ℤ) \ exceptional H B
      m ≤ 2 * W.card ∧ (∃ x ∈ W, ∃ y ∈ W, x ≠ y) ∧
      ∀ w ∈ W, ∀ a b c d f : ℤ, |b| ≤ (B : ℤ) → |d| ≤ (B : ℤ) → |f| ≤ (B : ℤ) →
        w * a = ((2 : ℤ)^k - 1 + 1 + w) * b →
        w * (((2 : ℤ)^k - 1) * c + d) = ((2 : ℤ)^k - 1 + 1 + w) * f →
        a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 := by
  filter_upwards [sample_budget_isLittleO.bound (show 0 < (1 / 2 : ℝ) by norm_num),
    sample_height_eventually, eventually_ge_atTop (3 : ℕ)] with m hm hlarge hm3
  intro k H B W
  have hs : (Finset.Ico (0 : ℤ) (m : ℤ)).card = m := by simp [Int.card_Ico]
  have hkeep : m - (k + 1) * (2 * B + 1) ≤ W.card := by
    have h := (sample_exceptional m).2.2.1 (Finset.Ico (0 : ℤ) (m : ℤ))
    rw [hs] at h
    exact h
  have hbudget : (((k + 1) * (2 * B + 1) : ℕ) : ℝ) ≤ 1 / 2 * (m : ℝ) := by
    change ‖(((k + 1) * (2 * B + 1) : ℕ) : ℝ)‖ ≤ 1 / 2 * ‖(m : ℝ)‖ at hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (((k + 1) * (2 * B + 1) : ℕ) : ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (m : ℝ) by positivity)] at hm
    exact hm
  have hsum : (m : ℝ) ≤ (W.card : ℝ) + (((k + 1) * (2 * B + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_iff_le_add.mp hkeep
  have hcard : m ≤ 2 * W.card := by
    have h : (m : ℝ) ≤ 2 * (W.card : ℝ) := by linarith only [hsum, hbudget]
    exact_mod_cast h
  refine ⟨hcard, Finset.one_lt_card.mp (by omega : 1 < W.card), ?_⟩
  intro w hw a b c d f hb hd hf heq1 heq2
  obtain ⟨h2,h5,h1,_,hlast⟩ := (sample_two_relations m).2 w a b c d f
    (Finset.mem_sdiff.mp hw).2 hb hd hf heq1 heq2
  exact ⟨h1,h2,(hlast hlarge).1,(hlast hlarge).2,h5⟩

end Q484.U27Actual
