import Mathlib
namespace Q484.Local
theorem fw_finite_ratio {Grid : Type} [Fintype Grid] {M C N g : ℕ}
    (hg : 1 ≤ g) (hn : 0 < N) (hm : M = C * N ^ (2 * (g - 1)))
    (size : Fintype.card Grid = N ^ (2 * g)) :
    (M : ℝ) / (Fintype.card Grid : ℝ) = (C : ℝ) / (N : ℝ)^2 := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have he : 2 * g = 2 * (g - 1) + 2 := by omega
  rw [hm, size, he]
  push_cast
  rw [pow_add]
  field_simp
theorem fwProjectedFloorBudget {Grid Idx : Type*} [Fintype Grid]
    (D : Idx → Finset Grid) (r : ℝ) (hr : 0 ≤ r)
    (hi : ∀ i, ((D i).card : ℝ) ≤ r * Fintype.card Grid) :
    let P := ⌊r * (Fintype.card Grid : ℝ)⌋₊
    (∀ i, (D i).card ≤ P) ∧
      (P : ℝ) ≤ r * Fintype.card Grid ∧
      (P : ℝ) / Fintype.card Grid ≤ r := by
  dsimp only
  have hnonneg : 0 ≤ r * (Fintype.card Grid : ℝ) :=
    mul_nonneg hr (Nat.cast_nonneg _)
  have hf := Nat.floor_le hnonneg
  refine ⟨fun i => Nat.le_floor (hi i), hf, ?_⟩
  by_cases h : Fintype.card Grid = 0
  · simpa [h] using hr
  · have hp : 0 < (Fintype.card Grid : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    exact (div_le_iff₀ hp).mpr hf
theorem fwDivisorUnion_power {F Grid : Type*} [Fintype F] [Fintype Grid] [DecidableEq Grid]
    (B : F → Finset Grid) (C : F → ℕ) (N g : ℕ) (hg : 1 ≤ g)
    (hgrid : Fintype.card Grid = N ^ (2*g))
    (h : ∀ t, (B t).card ≤ C t * N ^ (2*(g-1))) :
    (Finset.univ.biUnion B).card * N ^ 2 ≤ (∑ t, C t) * Fintype.card Grid := by
  refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  refine (Nat.mul_le_mul_right (N ^ 2) (h t)).trans ?_
  rw [Nat.mul_assoc, ← pow_add, show 2*(g-1)+2 = 2*g by omega, hgrid]
end Q484.Local
