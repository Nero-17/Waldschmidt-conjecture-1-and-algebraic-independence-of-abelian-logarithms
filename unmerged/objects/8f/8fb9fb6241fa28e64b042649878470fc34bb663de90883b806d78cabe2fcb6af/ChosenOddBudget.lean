import Q484.HeightFull.ChosenSampleFee
import Q484.SignedFull.DirectTrimCost
import Q484.HeightFull.ChosenGoodRowsCost
namespace Q484.HeightGrid
open Q484.Local Q484.ReceivingFull
set_option maxHeartbeats 1200000
theorem chosen_odd_budget {F X : Type} [Field F] [NumberField F] [AddCommGroup X] [Fintype X] [DecidableEq X]
    (p : ℕ) [Fact p.Prime] (S : Finset X) (R W W₁ height height₁ : ℝ)
    (hr : 2 ≤ R) (hw : 1 ≤ W) (hw₁ : W ≤ W₁)
    (hs : S.card = ⌈R^31⌉₊^2) (c : ℕ) (hc : (c:ℝ) ≤ R^64)
    (hf : ballThreshold F / Real.log 2 ≤ W)
    (hh : height ≤ W * Real.log 2) (hh₁ : height₁ ≤ W₁ * Real.log 2)
    {bits d J : ℕ} {H δ : ℝ} (hd : 0 < δ)
    (hgood : bits * Real.log 2 + d * Real.log (max 1 H) + 2 * J * Real.log (1/δ) ≤
      W * Real.log 2) :
    let M := W * R^66 + R^192
    0 ≤ W ∧ (2:ℝ)^bits * (max 1 H)^d / δ^J * (1/δ)^J ≤ (2:ℝ)^W ∧
    R^31 ≤ (⌈R^31⌉₊ : ℝ) ∧ (S.card:ℝ) ≤ R^64 ∧
    ∃ B B₁ : ℕ, ballThreshold F + S.card * height ≤ B * Real.log 2 ∧
      (B:ℝ) ≤ W * R^66 ∧ ballThreshold F + S.card * height₁ ≤ B₁ * Real.log 2 ∧
      (B₁:ℝ) ≤ W₁ * R^66 ∧ 0 ≤ M ∧
      max ((2:ℝ)^B) ((2:ℝ)^W * (S.card.factorial:ℝ)^c) ≤ (2:ℝ)^M ∧
      Real.logb 2 ((p^(2*⌈M / (Real.log p / Real.log 2)⌉₊) : ℕ) : ℝ) ≤ 2*M+2*Real.logb 2 p := by
  intro M
  obtain ⟨hp,hsz,B,hb,hB⟩ := chosen_sample_fee S R W height hr hw hs hf hh
  obtain ⟨_,_,B₁,hb₁,hB₁⟩ := chosen_sample_fee S R W₁ height₁ hr (hw.trans hw₁) hs (hf.trans hw₁) hh₁
  have hw0 := zero_le_one.trans hw
  exact ⟨hw0,chosenGoodRowsCost hd hgood,hp,hsz,B,B₁,hb,hB,hb₁,hB₁,
    chosen_trim_cost (p := p) hr hsz hc hB (le_mul_of_one_le_right hw0 (one_le_pow₀ (by linarith)))⟩
#print axioms chosen_odd_budget
end Q484.HeightGrid
