import Q484.HeightFull.ChosenPsiEvalClear
import Q484.SignedFull.DirectPsiH
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
noncomputable section
variable {R : Type} [CommRing R] {S : Subring R} {b d : ℕ}

theorem psiNatMem (S : Subring R) (n : ℕ) : (n:R) ∈ S := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem psiJetClear.shift_mem {k n : ℕ} (hk : k ≤ n) (x : PowerSeries R)
    (hx : psiJetClear S b d (PowerSeries.C ((b:R)^k * (k.factorial:R)^d) * x)) :
    (b:R)^n * (n.factorial:R)^d * PowerSeries.coeff (n-k) x ∈ S := by
  have hl := hx (n-k)
  rw [PowerSeries.coeff_C_mul] at hl
  have he : (n.factorial:R) = (n.choose k:R) * (k.factorial:R) * ((n-k).factorial:R) := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.cast_mul, Nat.cast_mul]
  have hh := S.mul_mem (S.pow_mem (psiNatMem S (n.choose k)) d) hl
  rw [he, show (b:R)^n = (b:R)^(n-k) * (b:R)^k by rw [←pow_add,Nat.sub_add_cancel hk]]
  convert hh using 1
  ring

variable {I J F : Type} [Field F] [CharZero F]
abbrev psiChartRing (I J F : Type) [Field F] [CharZero F] :=
  psiCoeffRing (MarkParam I J) (psiCoeffRing (ChosenGenerator I J) (integralClosure ℤ F).toSubring)

theorem psiHExponent_clear (g₂ : F) (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F)
    (j : I) (hw : ∀ i, psiJetClear (psiChartRing I J F) b 1 (W i))
    (hk : ∀ k m, IsIntegral ℤ (((b:F)^(k+1)*((k+1).factorial:F))*(psiHKernel g₂ k).coeff m)) :
    psiJetClear (psiChartRing I J F) b 1 (psiHExponent g₂ W j) := by
  intro n
  rw [psiHExponent,PowerSeries.coeff_mk,Finset.mul_sum]
  refine Subring.sum_mem _ fun k hkn => ?_
  rw [mul_left_comm]
  refine Subring.mul_mem _ (Subring.pow_mem _ (psiCoeffRing_X _ _) _) ?_
  apply psiJetClear.shift_mem (k:=k+1) (Finset.mem_range.mp hkn)
  have hc := psiJetClear.eval_scaled (C.comp C) W (psiHKernel g₂ k)
    ((b:F)^(k+1)*((k+1).factorial:F)) (fun m => psiCoeffRing_C (psiCoeffRing_C
      (show _ ∈ (integralClosure ℤ F).toSubring from hk k m))) hw
  simpa only [map_mul,map_pow,map_natCast,pow_one] using! hc

#print axioms psiHExponent_clear
end
end Q484.Signed.Direct
