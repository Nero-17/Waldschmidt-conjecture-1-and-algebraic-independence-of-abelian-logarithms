import Q484.HeightFull.ChosenPsiDoubleClear
import Q484.HeightDisk.LongUnits
import Q484.HeightFull.ChosenPsiIntegralRing
import Q484.SignedFull.DirectPsiScalarUnit

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial

theorem psiDoubleClear.inv_of_one {F : Type*} [Field F] {S : Subring F} {b d : ℕ}
    {u : PowerSeries F} (hu : psiDoubleClear S b d u) (h0 : PowerSeries.constantCoeff u = 1) :
    psiDoubleClear S b d u⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [PowerSeries.coeff_inv, h0, inv_one]
    by_cases hn : n = 0
    · subst n
      simpa only [ite_true, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, one_pow, mul_one]
        using S.one_mem
    rw [if_neg hn, neg_one_mul, mul_neg, Finset.mul_sum]
    apply S.neg_mem
    apply S.sum_mem
    rintro ⟨i,j⟩ hij
    split_ifs with hlt
    · have hs : i+j = n := by simpa using hij
      have hi := ih j hlt
      rw [← hs,Nat.mul_add 2 i j,← Nat.add_choose_mul_factorial_mul_factorial (2*i) (2*j), Nat.cast_mul, Nat.cast_mul,
        pow_add, mul_pow, mul_pow]
      have hm := S.mul_mem (S.pow_mem (psiDoubleClear.nat_mem S ((2*i+2*j).choose (2*j))) d)
        (S.mul_mem (hu i) hi)
      have he :
          (b:F)^i * (b:F)^j * (((((2*i+2*j).choose (2*j)):F)^d * ((2*i).factorial:F)^d) * ((2*j).factorial:F)^d) *
            (PowerSeries.coeff i u * PowerSeries.coeff j u⁻¹) =
          (((2*i+2*j).choose (2*j)):F)^d * (((b:F)^i * ((2*i).factorial:F)^d * PowerSeries.coeff i u) *
          ((b:F)^j * ((2*j).factorial:F)^d * PowerSeries.coeff j u⁻¹)) := by ring
      rw [← he] at hm
      exact hm
    · rw [mul_zero]
      exact S.zero_mem

variable {I F : Type} [Field F]
theorem psiScalarUnit_double (J : Type) (i : I) (u : PowerSeries F) {b d : ℕ}
    (hu : psiDoubleClear (integralClosure ℤ F).toSubring b d u) :
    psiDoubleClear (psiCoeffRing (MarkParam I J) (psiCoeffRing (ChosenGenerator I J)
      (integralClosure ℤ F).toSubring)) b d (psiScalarUnit J i u) := by
  intro n
  rw [psiScalarUnit_coeff, mul_left_comm]
  apply Subring.mul_mem _ (Subring.pow_mem _ (psiCoeffRing_X _ _) _)
  have h := psiCoeffRing_C (V:=MarkParam I J)
    (psiCoeffRing_C (V:=ChosenGenerator I J) (hu n))
  simp only [map_mul,map_pow,map_natCast] at h
  exact h

#print axioms psiDoubleClear.inv_of_one
#print axioms psiScalarUnit_double
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightDisk PowerSeries
theorem psiSUnit_double_formula {K : Type*} [Field K] [CharZero K] {S : Subring K} {b d : ℕ}
    {F : PowerSeries K} (hf : psiDoubleClear S b d F) (h0 : constantCoeff F = 1) :
    let Y := F - X * derivative F * C (2 : K)⁻¹
    psiDoubleClear S (2*b) d (F*Y⁻¹) ∧ constantCoeff (F*Y⁻¹) = 1 := by
  intro Y
  have hy : constantCoeff Y = 1 := by simp [Y,h0]
  have two : (2:K) ∈ S := by simpa using psiDoubleClear.nat_mem S 2
  have hF : psiDoubleClear S (2*b) d F := by
    intro n
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow, mul_assoc ((2:K)^n),mul_assoc ((2:K)^n)]
    exact S.mul_mem (S.pow_mem two n) (hf n)
  have hY : psiDoubleClear S (2*b) d Y := by
    intro n
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff,hy]
      simp
    | succ n =>
      unfold Y
      rw [map_sub,coeff_mul_C,coeff_succ_X_mul,coeff_derivative,mul_sub]
      apply S.sub_mem (hF _)
      have ht := S.mul_mem (S.pow_mem two n) (S.mul_mem (hf (n+1)) (psiDoubleClear.nat_mem S (n+1)))
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,pow_succ (2:K) n]
      rw [Nat.cast_succ] at ht
      convert ht using 1 <;> ring
  refine ⟨hF.mul (hY.inv_of_one hy),?_⟩
  have h := congrArg constantCoeff (PowerSeries.mul_inv_cancel Y (hy.trans_ne one_ne_zero))
  rw [map_mul,hy,one_mul,map_one] at h
  rw [map_mul,h0,one_mul,h]

variable {K : Type} [NormedField K] [CharZero K] {S : Subring K} {b d : ℕ}
    {F : PowerSeries K}

theorem psiSUnit_double (hf : psiDoubleClear S b d F) (h0 : constantCoeff F = 1) :
    psiDoubleClear S (2*b) d (sSeries F) := (psiSUnit_double_formula hf h0).1

#print axioms psiSUnit_double
end Q484.Signed.Direct
