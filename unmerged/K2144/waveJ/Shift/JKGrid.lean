import JShiftCard

namespace Q484.Main
open Finset

/-- Count on each fibre of the projection retaining the untested draws.
The projection may depend on the event, so different collision and row
tests can use different sets of free coordinates. -/
theorem common_shift_card_of_fibre_degree
    {Grid Test : Type} [Fintype Grid] [Nonempty Grid] [Fintype Test]
    (draws scale : ℕ) (degree : Test → ℕ)
    (bad : Test → Finset (Fin draws → Grid))
    (Base : Test → Type) [∀ t, Fintype (Base t)] [∀ t, DecidableEq (Base t)]
    (project : ∀ t, (Fin draws → Grid) → Base t)
    (fibre : ∀ t (b : Base t),
      ((bad t).filter fun s => project t s = b).card * scale ≤
        degree t * ((univ : Finset (Fin draws → Grid)).filter
          fun s => project t s = b).card)
    (budget : (∑ t, degree t) < scale) :
    (∑ t, (bad t).card) < Fintype.card (Fin draws → Grid) := by
  classical
  refine common_shift_card_of_grid_degree draws scale degree bad ?_ budget
  intro t
  have partition (S : Finset (Fin draws → Grid)) :
      (∑ b : Base t, (S.filter fun s => project t s = b).card) = S.card := by
    have count (b : Base t) : (S.filter fun s => project t s = b).card =
        ∑ s ∈ S, if project t s = b then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    simp only [count]
    rw [Finset.sum_comm]
    simp
  have h := Finset.sum_le_sum (s := univ) (fun b _ => fibre t b)
  rw [← Finset.sum_mul, ← Finset.mul_sum, partition, partition,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end Q484.Main
#print axioms Q484.Main.common_shift_card_of_fibre_degree
