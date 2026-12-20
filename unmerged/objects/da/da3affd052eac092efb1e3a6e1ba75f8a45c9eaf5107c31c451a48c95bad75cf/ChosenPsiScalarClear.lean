import Q484.HeightFull.ChosenPsiJetClear
import Q484.HeightFull.ChosenPsiIntegralRing
import Q484.SignedFull.DirectPsiScalarUnit

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial

private theorem nat_mem {R : Type*} [CommRing R] (S : Subring R) (n : ℕ) : (n:R) ∈ S := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem psiJetClear.inv_of_one {F : Type*} [Field F] {S : Subring F} {b d : ℕ}
    {u : PowerSeries F} (hu : psiJetClear S b d u) (h0 : PowerSeries.constantCoeff u = 1) :
    psiJetClear S b d u⁻¹ := by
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
      rw [← hs,← Nat.add_choose_mul_factorial_mul_factorial i j, Nat.cast_mul, Nat.cast_mul,
        pow_add, mul_pow, mul_pow]
      have hm := S.mul_mem (S.pow_mem (nat_mem S ((i+j).choose j)) d)
        (S.mul_mem (hu i) hi)
      have he :
          (b:F)^i * (b:F)^j * (((((i+j).choose j):F)^d * (i.factorial:F)^d) * (j.factorial:F)^d) *
            (PowerSeries.coeff i u * PowerSeries.coeff j u⁻¹) =
          (((i+j).choose j):F)^d * (((b:F)^i * (i.factorial:F)^d * PowerSeries.coeff i u) *
          ((b:F)^j * (j.factorial:F)^d * PowerSeries.coeff j u⁻¹)) := by ring
      rw [← he] at hm
      exact hm
    · rw [mul_zero]
      exact S.zero_mem

variable {I F : Type} [Field F]
theorem psiScalarUnit_clear (J : Type) (i : I) (u : PowerSeries F) {b d : ℕ}
    (hu : psiJetClear (integralClosure ℤ F).toSubring b d u) :
    psiJetClear (psiCoeffRing (MarkParam I J) (psiCoeffRing (ChosenGenerator I J)
      (integralClosure ℤ F).toSubring)) b d (psiScalarUnit J i u) := by
  intro n
  rw [psiScalarUnit_coeff, mul_left_comm]
  apply Subring.mul_mem _ (Subring.pow_mem _ (psiCoeffRing_X _ _) _)
  have h := psiCoeffRing_C (V:=MarkParam I J)
    (psiCoeffRing_C (V:=ChosenGenerator I J) (hu n))
  simp only [map_mul,map_pow,map_natCast] at h
  exact h

#print axioms psiJetClear.inv_of_one
#print axioms psiScalarUnit_clear
end Q484.Signed.Direct
