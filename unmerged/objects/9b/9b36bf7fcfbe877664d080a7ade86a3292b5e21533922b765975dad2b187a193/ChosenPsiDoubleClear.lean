import Q484.HeightFull.ChosenPsiJetClear
namespace Q484.Signed.Direct
variable {R : Type*} [CommRing R]

def psiDoubleClear (S : Subring R) (b d : ℕ) (x : PowerSeries R) : Prop :=
  ∀ h : ℕ, (b:R)^h * ((2*h).factorial:R)^d * PowerSeries.coeff h x ∈ S

namespace psiDoubleClear
variable {S : Subring R} {b d : ℕ} {x y : PowerSeries R}

theorem nat_mem (S : Subring R) (n : ℕ) : (n:R) ∈ S := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem add (hx : psiDoubleClear S b d x) (hy : psiDoubleClear S b d y) :
    psiDoubleClear S b d (x+y) := by
  intro h
  rw [map_add, mul_add]
  exact S.add_mem (hx h) (hy h)

theorem neg (hx : psiDoubleClear S b d x) : psiDoubleClear S b d (-x) := by
  intro h
  rw [map_neg, mul_neg]
  exact S.neg_mem (hx h)

theorem mul (hx : psiDoubleClear S b d x) (hy : psiDoubleClear S b d y) :
    psiDoubleClear S b d (x*y) := by
  intro h
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine S.sum_mem fun ⟨i,j⟩ hij => ?_
  have e : i+j = h := by simpa using hij
  subst h
  change (b:R)^(i+j) * ((2*(i+j)).factorial:R)^d *
    (PowerSeries.coeff i x * PowerSeries.coeff j y) ∈ S
  rw [Nat.mul_add 2 i j, ← Nat.add_choose_mul_factorial_mul_factorial (2*i) (2*j), Nat.cast_mul, Nat.cast_mul,
    pow_add, mul_pow, mul_pow]
  have hm := S.mul_mem (S.pow_mem (nat_mem S ((2*i+2*j).choose (2*j))) d)
    (S.mul_mem (hx i) (hy j))
  convert hm using 1 <;> ring

theorem C {c : R} (hc : c ∈ S) : psiDoubleClear S b d (PowerSeries.C c) := by
  intro h
  apply S.mul_mem (S.mul_mem (S.pow_mem (nat_mem S b) h) (S.pow_mem (nat_mem S (2*h).factorial) d))
  rw [PowerSeries.coeff_C]
  split <;> first | exact hc | exact S.zero_mem

theorem X (S : Subring R) (b d : ℕ) : psiDoubleClear S b d PowerSeries.X := by
  intro h
  apply S.mul_mem (S.mul_mem (S.pow_mem (nat_mem S b) h) (S.pow_mem (nat_mem S (2*h).factorial) d))
  rw [PowerSeries.coeff_X]
  split <;> first | exact S.one_mem | exact S.zero_mem

theorem pow (hx : psiDoubleClear S b d x) (n : ℕ) : psiDoubleClear S b d (x^n) := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using (C (b:=b) (d:=d) S.one_mem)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem sum {ι : Type*} (s : Finset ι) (x : ι → PowerSeries R)
    (hx : ∀ i ∈ s, psiDoubleClear S b d (x i)) : psiDoubleClear S b d (∑ i ∈ s, x i) := by
  intro h
  rw [map_sum, Finset.mul_sum]
  exact S.sum_mem fun i hi => hx i hi h

end psiDoubleClear

#print axioms psiDoubleClear.add
#print axioms psiDoubleClear.neg
#print axioms psiDoubleClear.mul
#print axioms psiDoubleClear.C
#print axioms psiDoubleClear.X
#print axioms psiDoubleClear.pow
#print axioms psiDoubleClear.sum
theorem psiJetClear.double {S : Subring R} {b d : ℕ} {x : PowerSeries R}
    (hx : psiJetClear S b d x) : psiDoubleClear S b d x := by
  intro h
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial (show h ≤ 2*h by omega)
  rw [hk, Nat.cast_mul, mul_pow]
  have hm := S.mul_mem (hx h) (S.pow_mem (psiDoubleClear.nat_mem S k) d)
  convert hm using 1 <;> ring

#print axioms psiJetClear.double
end Q484.Signed.Direct
