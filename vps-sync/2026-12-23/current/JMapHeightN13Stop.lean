import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace Q484.OneEquation
open Module

theorem n13Stop {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (b : ℕ) (W : ℕ → Submodule ℚ V) (h₀ : finrank ℚ (W 0) ≤ b)
    (nested : ∀ j < b, W (j+1) ≤ W j)
    (direction : ∀ j ≤ b, ∃ x : V, x ∈ W j ∧ x ≠ 0) :
    ∃ j < b, W j = W (j+1) ∧ ∃ x : V, x ∈ W j ∧ x ≠ 0 := by
  by_contra h
  have descent : ∀ j ≤ b, finrank ℚ (W j) + j ≤ b := by
    intro j
    induction j with
    | zero => intro _; simpa using h₀
    | succ j ih =>
      intro hj
      have hj' : j < b := hj
      have prev := ih hj'.le
      have drop : finrank ℚ (W (j+1)) < finrank ℚ (W j) := by
        by_contra! hr
        have he := Submodule.eq_of_le_of_finrank_le (nested j hj') hr
        exact h ⟨j,hj',he.symm,direction j hj'.le⟩
      omega
  obtain ⟨x,hx,hn⟩ := direction b le_rfl
  have nz : Nontrivial (W b) :=
    ⟨⟨⟨x,hx⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  have hp : 0 < finrank ℚ (W b) := Module.finrank_pos_iff.mpr nz
  have := descent b le_rfl
  omega
#print axioms n13Stop
end Q484.OneEquation
