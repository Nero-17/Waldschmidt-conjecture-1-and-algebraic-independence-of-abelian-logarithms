import U08CommonShift

namespace Q484.Main
open Finset

/-- Clear a common denominator in the incidence, collision and row-test
counts. The sample space consists of ordered independent grid draws. -/
theorem common_shift_card_of_grid_degree
    {Grid Test : Type} [Fintype Grid] [Nonempty Grid] [Fintype Test]
    (draws scale : ℕ) (degree : Test → ℕ)
    (bad : Test → Finset (Fin draws → Grid))
    (count : ∀ t, (bad t).card * scale ≤ degree t * Fintype.card Grid ^ draws)
    (budget : (∑ t, degree t) < scale) :
    (∑ t, (bad t).card) < Fintype.card (Fin draws → Grid) := by
  classical
  have pos : 0 < Fintype.card Grid ^ draws := pow_pos Fintype.card_pos _
  have strict : (∑ t, (bad t).card) * scale < scale * Fintype.card Grid ^ draws := by
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right budget pos)
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum (fun t _ => count t)
  rw [Fintype.card_fun, Fintype.card_fin]
  by_contra! h
  exact (not_le_of_gt strict) (by
    rw [Nat.mul_comm scale]
    exact Nat.mul_le_mul_right scale h)

end Q484.Main
#print axioms Q484.Main.common_shift_card_of_grid_degree
