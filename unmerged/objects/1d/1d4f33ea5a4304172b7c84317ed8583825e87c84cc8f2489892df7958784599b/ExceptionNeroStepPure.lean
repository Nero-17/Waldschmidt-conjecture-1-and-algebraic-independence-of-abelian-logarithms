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
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m i.val).symm
  have h2 : (n-i.val) * n.choose i.val = n * (n-1).choose i.val := by
    have H := Nat.add_one_mul_choose_eq (n-1) (n-1-i.val)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.choose_symm (by omega : i.val ≤ n-1),
      show n-1-i.val+1 = n-i.val by omega, Nat.choose_symm (le_of_lt hi)] at H
    exact (Nat.mul_comm _ _).trans H.symm
  have h3 : ((i.val:K)+1) * (n.choose (i.val+1) : K) =
      (n:K) * ((n-1).choose i.val : K) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using congrArg (fun m : ℕ => (m:K)) h1
  have h4 : ((n:K)-i.val) * (n.choose i.val : K) =
      (n:K) * ((n-1).choose i.val : K) := by
    rw [← Nat.cast_sub (le_of_lt hi)]
    simpa only [Nat.cast_mul] using congrArg (fun m : ℕ => (m:K)) h2
  simp only [exceptionNeroStepMap,Fin.val_castSucc,Fin.val_succ]
  rw [show n-i.val = n-1-i.val+1 by omega, show n-(i.val+1) = n-1-i.val by omega,
      pow_succ a, pow_succ b]
  linear_combination d * a^(n-1-i.val) * a * b^i.val * h4 -
    c * a^(n-1-i.val) * b^i.val * b * h3

#print axioms exceptionNeroStepPure
end Q484.Crystal


