import Q484.Tensor.ActualCost
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace Q484.Unnumbered20
open NumberField Module
open scoped NumberField Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem selectorLogCost (m e : ℕ) (h : m ≤ 2^e)
    (ℓ : ℝ) (h₀ : 0 ≤ ℓ) (h₃ : ℓ ≤ 3) :
    ℓ * Real.logb 2 m ≤ 3 * (e:ℝ) := by
  have hl : Real.logb 2 m ≤ (e:ℝ) := by
    by_cases hm : m = 0
    · rw [hm,Nat.cast_zero,Real.logb_zero]
      exact Nat.cast_nonneg _
    have hp : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hc : (m:ℝ) ≤ (2:ℝ)^e := by exact_mod_cast h
    have hb : (1:ℝ) < 2 := by norm_num
    have hx := Real.logb_le_logb_of_le hb hp hc
    rwa [Real.logb_pow,Real.logb_self_eq_one hb,mul_one] at hx
  exact (mul_le_mul_of_nonneg_left hl h₀).trans
    (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _))

theorem u29_laurent_selector_card {F L : Type} [Field F] [NumberField F] [Fintype L]
    (places : Finset (Ideal (𝓞 F))) (U s cardF cardL : ℕ)
    (hu : 40 ≤ U) (hs : s ≤ U)
    (hpCard : places.card ≤ finrank ℚ F)
    (hdCard : finrank ℚ F ≤ 2^(cardF * U))
    (hlCard : Fintype.card L ≤ 2^(cardL * U)) :
    let b : ℕ := 2^U
    let t := U^100
    let N := t*(b+s*(b+b)+b)+b
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let J := (Fin (2*N+1) × Bool) × T
    N ≤ 2^(102*U+2) ∧
    Fintype.card T ≤ 2^((cardF+cardL+cardF)*U) ∧
    Fintype.card J ≤ 2^((103+cardF+cardL+cardF)*U) ∧
    ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 3 →
      ℓ * Real.logb 2 (Fintype.card J) ≤ 3 * ((103:ℝ)+cardF+cardL+cardF) * U := by
  intro b t N T J
  have hu' : U < b := Nat.lt_two_pow_self (n := U)
  have ht : t ≤ 2^(100*U) := by
    rw [Nat.mul_comm 100 U,pow_mul]
    exact Nat.pow_le_pow_left hu'.le _
  have inner : b+s*(b+b)+b ≤ 2^(U+U+1) := by
    calc
      _ = (s+1)*(b+b) := by ring
      _ ≤ b*(b+b) := Nat.mul_le_mul_right _ (show s+1 ≤ b by omega)
      _ = 2^(U+U+1) := by rw [pow_succ,pow_add]; unfold b; ring
  have main : t*(b+s*(b+b)+b) ≤ 2^(102*U+1) := by
    apply (Nat.mul_le_mul ht inner).trans
    rw [← pow_add,show 100*U+(U+U+1) = 102*U+1 by omega]
  have hb : b ≤ 2^(102*U+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : U ≤ 102*U+1)
  have hn : N ≤ 2^(102*U+2) := by
    rw [show 102*U+2 = (102*U+1)+1 by omega,pow_succ]
    unfold N
    omega
  have hn' : (2*N+1)*2 ≤ 2^(103*U) := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (102*U+2)+3 ≤ 103*U by omega))
    rw [pow_add _ (102*U+2) 3]
    have hp : 0 < (2:ℕ)^(102*U+2) := by positivity
    rw [show (2:ℕ)^3 = 8 by decide]
    omega
  have he : Fintype.card (F →ₐ[ℚ] ℂ) ≤ 2^(cardF*U) := by
    rw [← Nat.card_eq_fintype_card]
    exact (card_algHom_le_finrank ℚ F ℂ).trans hdCard
  have hT : Fintype.card T ≤ 2^((cardF+cardL+cardF)*U) := by
    unfold T
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe]
    apply (Nat.mul_le_mul (hpCard.trans hdCard) (Nat.mul_le_mul hlCard he)).trans
    rw [← pow_add,← pow_add,add_mul,add_mul,add_assoc]
  have hJ : Fintype.card J ≤ 2^((103+cardF+cardL+cardF)*U) := by
    unfold J
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    apply (Nat.mul_le_mul hn' hT).trans
    rw [← pow_add,← add_mul,show 103+(cardF+cardL+cardF) = 103+cardF+cardL+cardF by omega]
  refine ⟨hn,hT,hJ,?_⟩
  intro ℓ h₀ h₃
  have h := selectorLogCost _ _ hJ ℓ h₀ h₃
  push_cast at h
  rw [mul_assoc]
  exact h

#print axioms u29_laurent_selector_card
end Q484.Unnumbered20
