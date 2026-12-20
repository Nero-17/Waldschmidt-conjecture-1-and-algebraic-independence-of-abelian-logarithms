import Mathlib
namespace Q484.Crystal
open Polynomial
variable {K I : Type} [Field K] [DecidableEq I]
noncomputable def neroLine (A B : K) : K[X] := Polynomial.C A + Polynomial.C B * X

theorem exceptionNeroDerivative (s : Finset I) (A B : K) (C D : I → K) :
    derivative (neroLine A B * ∏ i ∈ s, neroLine (C i) (D i)) =
      Polynomial.C ((s.card+1:K)*B) * (∏ i ∈ s, neroLine (C i) (D i)) +
      ∑ i ∈ s, Polynomial.C (A*D i - B*C i) * ∏ k ∈ s.erase i, neroLine (C k) (D k) := by
  have hd (a b : K) : derivative (neroLine a b) = Polynomial.C b := by
    simp [neroLine]
  let V := fun i => neroLine (C i) (D i)
  have he (i : I) (hi : i ∈ s) :
      neroLine A B * ((∏ k ∈ s.erase i, V k) * derivative (V i)) =
      Polynomial.C B * (∏ k ∈ s, V k) +
      Polynomial.C (A*D i - B*C i) * ∏ k ∈ s.erase i, V k := by
    rw [← Finset.mul_prod_erase s V hi,show derivative (V i) = Polynomial.C (D i) from hd _ _]
    unfold V neroLine
    rw [map_sub,map_mul,map_mul]
    ring
  change derivative (neroLine A B * ∏ i ∈ s, V i) = _
  rw [derivative_mul,hd,derivative_prod_finset,Finset.mul_sum,Finset.sum_congr rfl he,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  simp only [map_mul,map_add,map_natCast,map_one,V]
  ring

#print axioms exceptionNeroDerivative
end Q484.Crystal


