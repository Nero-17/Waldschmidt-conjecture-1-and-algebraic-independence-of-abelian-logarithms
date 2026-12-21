import Mathlib.Data.Finset.Lattice.Fold

namespace Q484.N3Flux

/-- The polynomial tensor is selected once, outside the grid quantifier. -/
theorem pickFixedTensor {Tensor Value : Type*} [Zero Tensor] [Zero Value]
    (evaluate : Tensor → Value) (atZero : evaluate 0 = 0)
    {target : Value} (hne : target ≠ 0) (grid : Tensor → ℕ → Prop)
    (h : ∃ H, evaluate H = target ∧ ∃ c₀, ∀ c ≥ c₀, grid H c) :
    ∃ H, H ≠ 0 ∧ evaluate H = target ∧ ∃ c₀, ∀ c ≥ c₀, grid H c := by
  obtain ⟨H, he, hg⟩ := h
  refine ⟨H, ?_, he, hg⟩
  intro hz
  subst H
  exact hne (he.symm.trans atZero)

/-- A positive precision exponent dominating every prescribed register
bound, including the case of an empty family. -/
theorem pickH {ι : Type*} (box : Finset ι) (bound : ι → ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ i ∈ box, bound i < H := by
  refine ⟨(box.sup bound).succ, Nat.succ_pos _, ?_⟩
  intro i hi
  exact Nat.lt_succ_of_le (Finset.le_sup (f := bound) hi)

/-- Apply the uniform precision test to the original fixed spaces. -/
theorem pickH_apply {ι : Type*} (box : Finset ι) (bound : ι → ℕ)
    {Node : ℕ → Type*} {Space : (n : ℕ) → Node n → Type*}
    (W : ∀ n j, Space n j) (test : ℕ → ∀ n j, Space n j → Prop)
    (h : ∀ H : ℕ, 0 < H → ∃ N : ℕ, ∀ n ≥ N, ∀ j, test H n j (W n j)) :
    ∃ H : ℕ, 0 < H ∧ (∀ i ∈ box, bound i < H) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ j, test H n j (W n j) := by
  obtain ⟨H, hp, hb⟩ := pickH box bound
  exact ⟨H, hp, hb, h H hp⟩

end Q484.N3Flux
