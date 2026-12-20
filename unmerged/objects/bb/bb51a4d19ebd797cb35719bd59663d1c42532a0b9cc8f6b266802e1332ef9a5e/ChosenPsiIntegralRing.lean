import Mathlib
namespace Q484.Signed.Direct
open MvPolynomial

def psiCoeffRing (V : Type) {R : Type} [CommRing R] (S : Subring R) :
    Subring (MvPolynomial V R) where
  carrier := {p | ∀ m, p.coeff m ∈ S}
  zero_mem' := by intro m; simp
  one_mem' := by
    classical
    intro m
    rw [coeff_one]
    split <;> simp
  add_mem' := by
    intro p q hp hq m
    exact S.add_mem (hp m) (hq m)
  neg_mem' := by
    intro p hp m
    exact S.neg_mem (hp m)
  mul_mem' := by
    classical
    intro p q hp hq m
    rw [MvPolynomial.coeff_mul]
    exact S.sum_mem fun t _ => S.mul_mem (hp t.1) (hq t.2)

theorem psiCoeffRing_C {V R : Type} [CommRing R] {S : Subring R} {a : R}
    (ha : a ∈ S) : MvPolynomial.C a ∈ psiCoeffRing V S := by
  classical
  intro m
  rw [coeff_C]
  split
  · exact ha
  · exact S.zero_mem

theorem psiCoeffRing_X {V R : Type} [CommRing R] (S : Subring R) (i : V) :
    MvPolynomial.X i ∈ psiCoeffRing V S := by
  classical
  intro m
  rw [coeff_X]
  split <;> simp

#print axioms psiCoeffRing_C
#print axioms psiCoeffRing_X
end Q484.Signed.Direct
