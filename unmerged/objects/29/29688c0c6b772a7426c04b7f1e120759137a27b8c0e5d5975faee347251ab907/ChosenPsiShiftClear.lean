import Q484.HeightFull.ChosenPsiIntegralRing
import Q484.HeightFull.ChosenPsiJetClear
import Q484.HeightFull.ChosenPsiDerivClear

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.CrystalFull MvPolynomial
variable {I J F : Type} [Field F] [CharZero F]

set_option maxHeartbeats 1200000 in
theorem directPsiShift_clear (b : ℕ) (g₂ : F) (hb : IsIntegral ℤ ((b:F)*(g₂/2)))
    (n₀ : ℕ) (i : I) (r : Fin 3) :
    psiJetClear (psiCoeffRing (MarkParam I J)
      (psiCoeffRing (ChosenGenerator I J) (integralClosure ℤ F).toSubring))
      b 1 (directPsiShift (J:=J) n₀ g₂ i r) := by
  classical
  let A := (integralClosure ℤ F).toSubring
  let R := psiCoeffRing (ChosenGenerator I J) A
  let S := psiCoeffRing (MarkParam I J) R
  have hc : C (n₀:F) * X (.inl ()) ∈ R :=
    R.mul_mem (psiCoeffRing_C (jet_nat_mem A n₀)) (psiCoeffRing_X A _)
  intro h
  rw [directPsiShift,PowerSeries.coeff_mk,pow_one,mul_add]
  apply S.add_mem
  · have hd : C ((b:F)^h) * directPsiDeriv (J:=J) g₂ i r h ∈ R := by
      intro m
      rw [coeff_C_mul]
      exact directPsiDeriv_clear b g₂ hb i r h m
    have he : (b : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F))^h *
        (h.factorial : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F)) = C (C ((b:F)^h * (h.factorial:F))) := by
      simp only [map_mul,map_pow,map_natCast]
    rw [he,← mul_assoc,← map_mul,← mul_assoc,← mul_assoc,← map_mul]
    rw [mul_assoc ((b:F)^h),mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos h).ne'),mul_one]
    exact S.mul_mem (psiCoeffRing_C (R.mul_mem hd (R.pow_mem hc h))) (S.pow_mem (psiCoeffRing_X R _) h)
  · apply S.mul_mem
    · exact S.mul_mem (S.pow_mem (psiJetClear.nat_mem S b) h) (psiJetClear.nat_mem S _)
    split
    · exact S.mul_mem (psiCoeffRing_C hc) (psiCoeffRing_X R _)
    · exact S.zero_mem

#print axioms directPsiShift_clear
end Q484.Signed.Direct


