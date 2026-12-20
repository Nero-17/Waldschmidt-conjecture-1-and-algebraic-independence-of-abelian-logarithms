import Q484.Crystal.ExceptionNeroStep
namespace Q484.Crystal
variable {K : Type} [Field K] {n : ℕ}

theorem exceptionNeroStepPure (a b c d : K) (i : Fin n) :
    (exceptionNeroStepMap n K
      ((fun j => c * (n.choose j.val : K) * a^(n-j.val) * b^j.val),
       (fun j => d * (n.choose j.val : K) * a^(n-j.val) * b^j.val))).2.2.2 i =
      (n : K) * ((n-1).choose i.val : K) * a^(n-1-i.val) * b^i.val * (a*d-b*c) := by
  have hi := i.isLt
  have h1 : (i.val+1) * n.choose (i.val+1) = n * (n-1).choose i.val := by
    cases n with
    | zero => omega
    | succ m =>
      simpa [Nat.mul_comm] using (Nat.succ_mul_choose_eq m i.val).symm
  have h2 : (n-i.val) * n.choose i.val = n * (n-1).choose i.val := by
    rw [← h1]
    exact (Nat.choose_succ_right_eq n i.val).symm
  have h3 : ((i.val:K)+1) * (n.choose (i.val+1) : K) =
      (n:K) * ((n-1).choose i.val : K) := by exact_mod_cast h1
  have h4 : ((n:K)-i.val) * (n.choose i.val : K) =
      (n:K) * ((n-1).choose i.val : K) := by
    rw [← Nat.cast_sub (le_of_lt hi)]
    exact_mod_cast h2
  simp only [exceptionNeroStepMap,Fin.val_castSucc,Fin.val_succ]
  rw [show n-i.val = n-1-i.val+1 by omega, show n-(i.val+1) = n-1-i.val by omega,
      pow_succ a, pow_succ b]
  linear_combination d * a^(n-1-i.val) * a * b^i.val * h4 -
    c * a^(n-1-i.val) * b^i.val * b * h3

#print axioms exceptionNeroStepPure
end Q484.Crystal
