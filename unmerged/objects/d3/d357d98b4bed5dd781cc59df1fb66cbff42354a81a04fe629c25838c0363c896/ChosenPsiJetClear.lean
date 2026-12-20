import Mathlib
namespace Q484.Signed.Direct
variable {R : Type*} [CommRing R]

def psiJetClear (S : Subring R) (b d : ℕ) (x : PowerSeries R) : Prop :=
  ∀ h : ℕ, (b:R)^h * (h.factorial:R)^d * PowerSeries.coeff h x ∈ S

namespace psiJetClear
variable {S : Subring R} {b d : ℕ} {x y : PowerSeries R}

private theorem nat_mem (S : Subring R) (n : ℕ) : (n:R) ∈ S := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem add (hx : psiJetClear S b d x) (hy : psiJetClear S b d y) :
    psiJetClear S b d (x+y) := by
  intro h
  rw [map_add, mul_add]
  exact S.add_mem (hx h) (hy h)

theorem neg (hx : psiJetClear S b d x) : psiJetClear S b d (-x) := by
  intro h
  rw [map_neg, mul_neg]
  exact S.neg_mem (hx h)

theorem mul (hx : psiJetClear S b d x) (hy : psiJetClear S b d y) :
    psiJetClear S b d (x*y) := by
  intro h
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine S.sum_mem fun ⟨i,j⟩ hij => ?_
  have e : i+j = h := by simpa using hij
  subst h
  change (b:R)^(i+j) * ((i+j).factorial:R)^d *
    (PowerSeries.coeff i x * PowerSeries.coeff j y) ∈ S
  rw [← Nat.add_choose_mul_factorial_mul_factorial i j, Nat.cast_mul, Nat.cast_mul,
    pow_add, mul_pow, mul_pow]
  have hm := S.mul_mem (S.pow_mem (nat_mem S ((i+j).choose i)) d)
    (S.mul_mem (hx i) (hy j))
  convert hm using 2 <;> ring

theorem C {c : R} (hc : c ∈ S) : psiJetClear S b d (PowerSeries.C c) := by
  intro h
  apply S.mul_mem (S.mul_mem (S.pow_mem (nat_mem S b) h) (S.pow_mem (nat_mem S h.factorial) d))
  rw [PowerSeries.coeff_C]
  split <;> first | exact hc | exact S.zero_mem

theorem X (S : Subring R) (b d : ℕ) : psiJetClear S b d PowerSeries.X := by
  intro h
  apply S.mul_mem (S.mul_mem (S.pow_mem (nat_mem S b) h) (S.pow_mem (nat_mem S h.factorial) d))
  rw [PowerSeries.coeff_X]
  split <;> first | exact S.one_mem | exact S.zero_mem

theorem pow (hx : psiJetClear S b d x) (n : ℕ) : psiJetClear S b d (x^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using (C (b:=b) (d:=d) S.one_mem)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem sum {ι : Type*} (s : Finset ι) (x : ι → PowerSeries R)
    (hx : ∀ i ∈ s, psiJetClear S b d (x i)) : psiJetClear S b d (∑ i ∈ s, x i) := by
  intro h
  rw [map_sum, Finset.mul_sum]
  exact S.sum_mem fun i hi => hx i hi h

end psiJetClear

#print axioms psiJetClear.add
#print axioms psiJetClear.neg
#print axioms psiJetClear.mul
#print axioms psiJetClear.C
#print axioms psiJetClear.X
#print axioms psiJetClear.pow
#print axioms psiJetClear.sum
end Q484.Signed.Direct
