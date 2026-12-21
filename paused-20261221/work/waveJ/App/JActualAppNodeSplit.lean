import JActualAppChainExpense
namespace Q484.Spectral
theorem actualNodeSplit29 (cost : ℕ → ℝ) (s t : ℕ) (γ w first last : ℝ)
    (hfirst : (∑ j : Fin s, cost j.rev.val) ≤ first)
    (hlast : cost s ≤ last)
    (hbudget : (t : ℝ) * (first + last + γ / 2) ≤ w) :
    (t : ℝ) * ((∑ i : Fin (s + 1), cost i.val) + γ / 2) ≤ w := by
  have hr : (∑ j : Fin s, cost j.rev.val) = ∑ j : Fin s, cost j.val :=
    Equiv.sum_comp (Fin.revPerm : Equiv (Fin s) (Fin s)) (fun j => cost j.val)
  rw [hr] at hfirst
  rw [Fin.sum_univ_castSucc]
  change (t : ℝ) * ((∑ j : Fin s, cost j.val) + cost s + γ / 2) ≤ w
  refine (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg t)).trans hbudget
  linarith only [hfirst, hlast]
#print axioms actualNodeSplit29
end Q484.Spectral
