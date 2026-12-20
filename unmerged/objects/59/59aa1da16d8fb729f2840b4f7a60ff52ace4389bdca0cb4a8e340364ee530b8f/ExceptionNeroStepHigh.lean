import Mathlib
namespace Q484.Crystal
variable {K : Type*} [CommSemiring K] {n : ℕ}

def exceptionNeroHigh (a b : K) (u : Fin n → K) : Fin (n+2) → K :=
  Fin.cons a (Fin.snoc u b)

theorem exceptionNeroStepHigh (x y : Fin (n+1) → K) (X : K) :
    (∑ k : Fin (n+2), exceptionNeroHigh (x 0) (y (Fin.last n))
      (fun i : Fin n => x i.succ + y i.castSucc) k * X ^ k.val) =
    (∑ i, x i * X ^ i.val) + X * ∑ i, y i * X ^ i.val := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i : Fin (n+1) =>
    exceptionNeroHigh (x 0) (y (Fin.last n)) (fun j : Fin n => x j.succ + y j.castSucc)
      i.succ * X ^ i.succ.val), Fin.sum_univ_succ (fun i => x i * X ^ i.val),
    Fin.sum_univ_castSucc (fun i => y i * X ^ i.val)]
  simp only [exceptionNeroHigh, Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
    add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have h : (∑ i : Fin n, y i.castSucc * X ^ (i.val + 1)) =
      ∑ i : Fin n, X * (y i.castSucc * X ^ i.val) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring_nf <;> rfl

#print axioms exceptionNeroStepHigh
end Q484.Crystal
