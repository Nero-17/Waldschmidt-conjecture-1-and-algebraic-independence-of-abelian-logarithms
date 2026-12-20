import Q484.Unnumbered.RectFive
import Q484.Unnumbered.RectReduction

namespace Q484.Tensor
open Real

theorem rectLatticeBudget {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N)
    (hl : 400 ≤ log m / log 2) {shift : ℝ} (hs : shift ≤ 1/50) :
    let H := (2:ℤ)^⌊(19/20 : ℝ) * (log m / log 2)⌋₊ - 1
    (∀ x, x ∈ rectLattice H ↔
      ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k) ∧
    (rectLattice H).map (rectReduce N) = rectSpace H N ∧
    (rectSubgroup hm H).index = m ∧
    (rectSubgroup hm H ⊔ (rectLattice H).map (rectReduce N)).index = m ∧
    (∀ τ z : ℂ, let t := sepZ τ z - ((z^2 + H*z)/(1+H)) • sepZ τ 1
      (fun k : Fin 3 × Fin 3 => t k.1 k.2) ∈ Submodule.span ℂ
        (Set.range fun j k => (rectFive H j k : ℂ))) ∧
    (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H : ℝ) ∧
    ((2:ℝ) ^ Real.sqrt (log m / log 2)) ^ ((1:ℝ)/4 + shift) *
      (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤
      ((rectSubgroup hm H ⊔ (rectLattice H).map (rectReduce N)).index : ℝ) := by
  intro H
  have hn : 1 ≤ ⌊(19/20 : ℝ) * (log m / log 2)⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have hh : 1 ≤ H := by
    have h := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) hn
    unfold H
    omega
  refine ⟨rectFive_basis H, rectReduction H N, rectSubgroup_index hm H,
    rectReduction_index hm H, fun τ z => rectFive_sample τ z H ?_, rectFive_cost H hh, ?_⟩
  · exact_mod_cast (show 1 + H ≠ 0 by omega)
  · rw [rectReduction_index]
    exact rectFive_budget (m := (m : ℝ)) (Nat.cast_pos.mpr (NeZero.pos m)) hl hs

#print axioms rectLatticeBudget
end Q484.Tensor

