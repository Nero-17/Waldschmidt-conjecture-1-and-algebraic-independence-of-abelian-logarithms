import JWAppRoute
import JXAppRho

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

/-- A single alphabet assignment gives compatible local words at every site,
including sites with no incident index. -/
theorem original_shared_entry25 {S J : Type} [Fintype S] [Fintype J]
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))
    (D : S → Type) [∀ i, Fintype (D i)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)) :
    1 ≤ (Fintype.card (∀ i, D i) : ℝ) ∧
      ∃ z : ∀ i, D i, ∃ a : ∀ j, A j,
        ∀ i j (h : i ∈ support j), read i (z i) j h = a j := by
  let a : ∀ j, A j := fun j => Classical.choice (Fintype.card_pos_iff.mp (ha j))
  let z : ∀ i, D i := fun i => (read i).symm (fun j _ => a j)
  have hn : 0 < Fintype.card (∀ i, D i) := Fintype.card_pos_iff.mpr ⟨z⟩
  refine ⟨?_, z, a, ?_⟩
  · exact_mod_cast Nat.succ_le_of_lt hn
  · intro i j h
    simp [z]

/-- The unit entry controls the whole sum of squared errors' normalizer. -/
theorem unit_entry_frobenius25 {T : Type*} [Fintype T] (Y : T → ℝ)
    (z : T) (hz : Y z = 1) :
    Y ≠ 0 ∧ 1 ≤ Real.sqrt (∑ x, (Y x) ^ 2) := by
  constructor
  · intro h
    simp [h] at hz
  · have hs : (Y z) ^ 2 ≤ ∑ x, (Y x) ^ 2 :=
      Finset.single_le_sum (f := fun x => (Y x) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
    rw [hz, one_pow] at hs
    simpa using Real.sqrt_le_sqrt hs

end Q484.Crystal.NeroFirstCopy
