import Mathlib
namespace Q484.Katz

theorem entry77GridPrecision (p : ℝ) (hp : 1 < p) (x ρ : ℝ) (hx : 0 ≤ x) (hr : x < ρ) :
    ∃ W L : ℝ, 0 ≤ W ∧ p ≤ (2:ℝ)^W ∧ 0 < L ∧ x/ρ ≤ (2:ℝ)^(-L) := by
  have hρ := hx.trans_lt hr
  have h : x/ρ < 1 := (div_lt_one hρ).mpr hr
  let y := (x/ρ+1)/2
  have hy : 0 < y := by unfold y; positivity
  have hy' : y < 1 := by unfold y; linarith
  have eh : (2:ℝ)^(Real.logb 2 y) = y :=
    Real.rpow_logb (by norm_num) (by norm_num) hy
  refine ⟨Real.logb 2 p,-Real.logb 2 y,?_,?_,?_,?_⟩
  · exact div_nonneg (Real.log_nonneg hp.le) (Real.log_nonneg (by norm_num))
  · exact (Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num)
      (zero_lt_one.trans hp)).ge
  · exact neg_pos.mpr (div_neg_of_neg_of_pos (Real.log_neg hy hy') (Real.log_pos (by norm_num)))
  · rw [neg_neg,eh]
    unfold y
    linarith

theorem entry77GridPrecisionBound (E : ℕ) (W L C₁ : ℝ) (hW : 0 ≤ W) (hL : 0 < L)
    (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : ℝ), 0 ≤ P → ∀ bits J₀ D : ℕ,
    let H := ⌈(W*(E*(D+(J₀+1)+1) : ℕ) + 40*(P+((bits:ℝ)+C₁*((J₀:ℝ)+D))/40))/L⌉₊
    (H:ℝ) ≤ C*(1+P+bits+J₀+D) := by
  refine ⟨(2*W*E+41+C₁)/L+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro P hP bits J₀ D H
  let S := 1+P+(bits:ℝ)+J₀+D
  have hs : 1 ≤ S := by
    unfold S
    linarith [Nat.cast_nonneg (α:=ℝ) bits,Nat.cast_nonneg (α:=ℝ) J₀,Nat.cast_nonneg (α:=ℝ) D]
  have h₁ : (D:ℝ)+(J₀+1)+1 ≤ 2*S := by
    unfold S
    linarith [Nat.cast_nonneg (α:=ℝ) bits,Nat.cast_nonneg (α:=ℝ) J₀,Nat.cast_nonneg (α:=ℝ) D]
  have h₂ : (J₀:ℝ)+D ≤ S := by unfold S; linarith [Nat.cast_nonneg (α:=ℝ) bits]
  have h₃ : 40*P+bits ≤ 41*S := by
    unfold S
    linarith [Nat.cast_nonneg (α:=ℝ) bits,Nat.cast_nonneg (α:=ℝ) J₀,Nat.cast_nonneg (α:=ℝ) D]
  unfold H
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  refine add_le_add (div_le_div_of_nonneg_right ?_ hL.le) hs
  push_cast
  change _ ≤ (2*W*E+41+C₁)*S
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ W*(E:ℝ) by positivity),
    mul_le_mul_of_nonneg_left h₂ hC₁,h₃]

#print axioms entry77GridPrecision
#print axioms entry77GridPrecisionBound
end Q484.Katz
