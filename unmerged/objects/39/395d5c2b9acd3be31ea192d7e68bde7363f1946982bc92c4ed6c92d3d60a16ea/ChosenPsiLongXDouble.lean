import Q484.HeightDisk.LongX
import Q484.HeightFull.ChosenPsiScalarDouble

namespace Q484.Signed.Direct
open Q484.HeightDisk PowerSeries
variable {F : Type} [NormedField F] {S : Subring F} {b d : ℕ} {A T : PowerSeries F}

private theorem longDoubleNatMem (S : Subring F) (n : ℕ) : (n:F) ∈ S := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem longSeries_double (hA : psiDoubleClear S b d A) (hT : psiDoubleClear S b d T) :
    psiDoubleClear S b d (longSeries A T) := by
  intro n
  rw [longSeries,coeff_mk,Finset.mul_sum]
  refine S.sum_mem fun i hi => ?_
  have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have step (j : ℕ) : (b:F)^(i+j) * ((2*(i+j)).factorial:F)^d *
      (coeff i A * coeff j (T^i)) ∈ S := by
    rw [Nat.mul_add, ← Nat.add_choose_mul_factorial_mul_factorial (2*i) (2*j), Nat.cast_mul, Nat.cast_mul,
      pow_add, mul_pow, mul_pow]
    have hm := S.mul_mem (S.pow_mem (longDoubleNatMem S ((2*i+2*j).choose (2*j))) d)
      (S.mul_mem (hA i) (hT.pow i j))
    convert hm using 1
    ring
  simpa only [Nat.add_sub_of_le hi'] using step (n-i)

theorem longX_double (hA : psiDoubleClear S b d A) (hT : psiDoubleClear S b d T)
    (h0 : constantCoeff T = 1) {b₂ : F} (hb : (b:F) * (b₂/12) ∈ S) :
    psiDoubleClear S b d (longX A T b₂) := by
  have hi := hT.inv_of_one h0
  refine ((hi.mul hi).mul (longSeries_double hA hT)).add ?_
  intro n
  rw [coeff_mul_C,coeff_X_pow]
  split_ifs with h
  · subst n
    rw [one_mul,pow_two,mul_right_comm,mul_assoc (b:F) (b:F)]
    exact S.mul_mem (S.mul_mem (longDoubleNatMem S b) hb)
      (S.pow_mem (longDoubleNatMem S _) _)
  · rw [zero_mul,mul_zero]
    exact S.zero_mem

theorem longX_one (b₂ : F) (hA0 : constantCoeff A = 1) (hT0 : constantCoeff T = 1) :
    constantCoeff (longX A T b₂) = 1 := by
  have hs : constantCoeff (longSeries A T) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, longSeries_zero, coeff_zero_eq_constantCoeff_apply, hA0]
  simp [longX, hs, hT0]

#print axioms longX_one
#print axioms longSeries_double
#print axioms longX_double
end Q484.Signed.Direct

