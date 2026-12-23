import U25_Setup
import Q484.Unnumbered.RectFive
import Q484.Unnumbered.RectReduction

namespace Q484.Tensor.U25

theorem saturated (m : ℕ) (x : Fin 3 × Fin 3 → ℤ) (a : ℤ) (ha : a ≠ 0)
    (h : a • x ∈ rectLattice (height m)) : x ∈ rectLattice (height m) := by
  refine ⟨fun i j => mul_left_cancel₀ ha ?_, mul_left_cancel₀ ha ?_⟩
  · simpa only [Pi.smul_apply, smul_eq_mul] using h.1 i j
  · have hv := h.2
    simp only [Pi.smul_apply, smul_eq_mul] at hv
    exact hv.trans (mul_left_comm _ _ _)

theorem lattice {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N) :
    (∀ x, x ∈ rectLattice (height m) ↔
      ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive (height m) j k) ∧
    (rectLattice (height m)).map (rectReduce N) = rectSpace (height m) N ∧
    (rectSubgroup hm (height m)).index = m ∧
    (rectSubgroup hm (height m) ⊔ (rectLattice (height m)).map (rectReduce N)).index = m ∧
    (∀ z : ℂ, (fun k : Fin 3 × Fin 3 => sample m z k.1 k.2) ∈
      Submodule.span ℂ (Set.range fun j k => (rectFive (height m) j k : ℂ))) ∧
    (1 ≤ height m → (∏ j, ‖fun k => (rectFive (height m) j k : ℝ)‖) = (height m : ℝ)) := by
  exact ⟨rectFive_basis _, rectReduction _ N, rectSubgroup_index hm _,
    rectReduction_index hm _, fun z => rectFive_sample (2 * Real.pi * Complex.I) z
      (height m) (denominator m), rectFive_cost (height m)⟩

end Q484.Tensor.U25
