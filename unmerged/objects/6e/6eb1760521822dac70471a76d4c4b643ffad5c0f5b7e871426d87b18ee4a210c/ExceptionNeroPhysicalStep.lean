import Q484.Crystal.ExceptionNeroDerivative

namespace Q484.Crystal
open Polynomial
variable {K I : Type} [Field K] [DecidableEq I]

theorem exceptionNeroPhysicalStep (s : Finset I) (A B : K) (c d : I → K) (b : ℕ) :
    let V := ∏ i ∈ s, neroLine (c i) (d i)
    let W := neroLine A B * V
    let R := ∑ i ∈ s, (A*d i-B*c i) *
      (∏ k ∈ s.erase i, neroLine (c k) (d k)).coeff b
    ((s.card : K)+1) * B * V.coeff b = ((b:K)+1) * W.coeff (b+1) - R ∧
    ((s.card : K)+1) * A * V.coeff (b+1) =
      ((s.card : K)-b) * W.coeff (b+1) + R := by
  intro V W R
  have h := congrArg (fun p : K[X] => p.coeff b) (exceptionNeroDerivative s A B c d)
  simp only [coeff_derivative, coeff_add, coeff_C_mul, finsetSum_coeff,
    Nat.cast_add, Nat.cast_one] at h
  have he : W.coeff (b+1) * ((b:K)+1) = ((s.card:K)+1)*B*V.coeff b + R := by
    simpa only [mul_comm] using h
  have split : W.coeff (b+1) = A * V.coeff (b+1) + B * V.coeff b := by
    change ((C A + C B * X) * V).coeff (b+1) = _
    rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul]
  constructor
  · linear_combination -he
  · linear_combination he - ((s.card:K)+1) * split

#print axioms exceptionNeroPhysicalStep
end Q484.Crystal
