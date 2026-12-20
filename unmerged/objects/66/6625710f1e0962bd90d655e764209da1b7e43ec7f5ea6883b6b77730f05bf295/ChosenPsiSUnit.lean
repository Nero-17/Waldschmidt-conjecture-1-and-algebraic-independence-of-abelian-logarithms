import Q484.HeightFull.ChosenPsiScalarClear
import Q484.HeightDisk.LongUnits

namespace Q484.Signed.Direct
open Q484.HeightDisk PowerSeries

private theorem psiNat {K : Type*} [Field K] (S : Subring K) (m : ℕ) : (m:K) ∈ S := by
  induction m with
  | zero => rw [Nat.cast_zero]; exact S.zero_mem
  | succ m ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem

theorem psiSUnit_formula {K : Type*} [Field K] [CharZero K] {S : Subring K} {b d : ℕ}
    {F : PowerSeries K} (hf : psiJetClear S b d F) (h0 : constantCoeff F = 1) :
    let Y := F - X * derivative F * C (2 : K)⁻¹
    psiJetClear S (2*b) d (F*Y⁻¹) ∧ constantCoeff (F*Y⁻¹) = 1 := by
  intro Y
  have hy : constantCoeff Y = 1 := by simp [Y,h0]
  have two : (2:K) ∈ S := by simpa using psiNat S 2
  have hF : psiJetClear S (2*b) d F := by
    intro n
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow, mul_assoc ((2:K)^n),mul_assoc ((2:K)^n)]
    exact S.mul_mem (S.pow_mem two n) (hf n)
  have hY : psiJetClear S (2*b) d Y := by
    intro n
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff,hy]
      simp
    | succ n =>
      unfold Y
      rw [map_sub,coeff_mul_C,coeff_succ_X_mul,coeff_derivative,mul_sub]
      apply S.sub_mem (hF _)
      have ht := S.mul_mem (S.pow_mem two n) (S.mul_mem (hf (n+1)) (psiNat S (n+1)))
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_pow,pow_succ (2:K) n]
      rw [Nat.cast_succ] at ht
      convert ht using 1 <;> ring
  refine ⟨hF.mul (hY.inv_of_one hy),?_⟩
  have h := congrArg constantCoeff (PowerSeries.mul_inv_cancel Y (hy.trans_ne one_ne_zero))
  rw [map_mul,hy,one_mul,map_one] at h
  rw [map_mul,h0,one_mul,h]

variable {K : Type} [NormedField K] [CharZero K] {S : Subring K} {b d : ℕ}
    {F : PowerSeries K}

theorem psiSUnit_clear (hf : psiJetClear S b d F) (h0 : constantCoeff F = 1) :
    psiJetClear S (2*b) d (sSeries F) := (psiSUnit_formula hf h0).1

theorem psiSUnit_one (h0 : constantCoeff F = 1) : constantCoeff (sSeries F) = 1 := by
  have hy : constantCoeff (ySeries F) = 1 := by simp [ySeries,h0]
  have h := congrArg constantCoeff (PowerSeries.mul_inv_cancel (ySeries F) (hy.trans_ne one_ne_zero))
  rw [map_mul,hy,one_mul,map_one] at h
  rw [sSeries,map_mul,h0,one_mul,h]

#print axioms psiSUnit_clear
#print axioms psiSUnit_one
end Q484.Signed.Direct
