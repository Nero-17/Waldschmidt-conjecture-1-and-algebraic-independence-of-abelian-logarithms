import Q484.HeightComplex.BadBudget
import Q484.Smooth.JetLayers
namespace Q484.JointCrystal
open Q484.Smooth Q484.Height
theorem chainWideBad {d N J : ℕ} [NeZero N] (hd : 0 < d) {R : ℝ} (hr : 1 ≤ R)
    (hs : ⌊R⌋₊^40 ≤ N) :
    ∃ bad : ℕ, bad * ⌊R⌋₊^40 ≤ 2 * Fintype.card (HpGrid d N) ∧
      hpDeleted d N J R ≤ bad * (jetIndices d J).card := by
  let n := Fintype.card (HpGrid d N)
  have hnr : N ≤ n := by
    let f : ZMod N → HpGrid d N := fun z => Multiplicative.ofAdd (fun _ => z)
    have hf : Function.Injective f := fun a b h => congrArg (fun y : HpGrid d N => y.toAdd ⟨0,hd⟩) h
    simpa only [ZMod.card] using Fintype.card_le_of_injective f hf
  have hrp := zero_lt_one.trans_le hr
  let bad := ⌈(n:ℝ)/R^40⌉₊
  refine ⟨bad,?_,?_⟩
  · have h : (bad:ℝ) ≤ (n:ℝ)/R^40+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h₁ : ((⌊R⌋₊:ℝ)^40) ≤ n := by exact_mod_cast hs.trans hnr
    have h₂ : (⌊R⌋₊:ℝ)^40 ≤ R^40 := pow_le_pow_left₀ (by positivity) (Nat.floor_le hrp.le) _
    have h₃ : (bad:ℝ)*(⌊R⌋₊:ℝ)^40 ≤ 2*n := by
      apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (⌊R⌋₊:ℝ)^40)).trans
      rw [add_mul,one_mul,two_mul]
      exact add_le_add ((mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ (n:ℝ)/R^40)).trans
        (div_mul_cancel₀ _ (by positivity)).le) h₁
    exact_mod_cast h₃
  · rw [jetIndices_card_eq]
    apply Nat.cast_le (α:=ℝ) |>.mp
    unfold hpDeleted
    apply (Nat.floor_le (by positivity)).trans
    rw [Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_comm (bad:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
#print axioms chainWideBad
end Q484.JointCrystal
