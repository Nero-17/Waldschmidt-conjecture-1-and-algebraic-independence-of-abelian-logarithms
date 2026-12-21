import JAppChar
import JAppEarly

namespace Q484.JAppEarly

/-- A proper subgroup containing all symmetric tensors forces a collision of
    the restricted Fourier labels and of the complex directional values. -/
theorem proper_symmetric_collision {N : ℕ} [NeZero N]
    (S : AddSubgroup (Fin 3 → Fin 3 → ZMod N)) (proper : S ≠ ⊤)
    (diagonal : ∀ i : Fin 3, Pi.single i (Pi.single i (1 : ZMod N)) ∈ S)
    (symmetric : ∀ i j : Fin 3,
      Pi.single i (Pi.single j (1 : ZMod N)) +
      Pi.single j (Pi.single i (1 : ZMod N)) ∈ S)
    (h : Fin 3 → Fin 3 → ℂ) (symm : ∀ i j, h i j = h j i) :
    ∃ a b : Fin 3 → Fin 3 → ℕ,
      (∀ i j, a i j < N ∧ b i j < N) ∧ a ≠ b ∧
      (∀ x ∈ S, (∑ i, ∑ j, (a i j : ZMod N) * x i j) =
        ∑ i, ∑ j, (b i j : ZMod N) * x i j) ∧
      (∑ i, ∑ j, (a i j : ℂ) * h i j) =
        ∑ i, ∑ j, (b i j : ℂ) * h i j := by
  obtain ⟨c, diag, skew, nonzero, vanish⟩ :=
    subgroup_alternating_character S proper diagonal symmetric
  obtain ⟨a, b, bounds, distinct, diff, values⟩ :=
    alternating_frequency_collision c diag skew nonzero h symm
  refine ⟨a, b, bounds, distinct, ?_, values⟩
  intro x hx
  apply sub_eq_zero.mp
  simp only [← Finset.sum_sub_distrib, ← sub_mul, diff]
  exact vanish x hx

end Q484.JAppEarly
