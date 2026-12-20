import Q484.HeightFull.ChosenPsiDoubleClear
import Q484.HeightDisk.SigmaLog
import Q484.HeightGrid.HExp
namespace Q484.Signed.Direct.psiDoubleClear
open PowerSeries Q484.HeightGrid
variable {K : Type*} [NormedField K] [CharZero K] {S : Subring K} {b d : ℕ} {f : PowerSeries K}

theorem sigmaLog (hf : psiDoubleClear S b d f) :
    psiDoubleClear S b (d+1) (Q484.HeightDisk.sigmaLog f) := by
  intro k
  match k with
  | 0 =>
    rw [coeff_zero_eq_constantCoeff, Q484.HeightDisk.sigmaLog_constantCoeff, mul_zero]
    exact S.zero_mem
  | 1 =>
    rw [Q484.HeightDisk.sigmaLog_linear, mul_zero]
    exact S.zero_mem
  | n+2 =>
    obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial (show n+2 ≤ 2*(n+2) by omega)
    have he : (((2*(n+2)).factorial : ℕ) : K) *
        (((n+2:ℕ):K) * ((n+1:ℕ):K))⁻¹ = (n.factorial:K) * (a:K) := by
      rw [ha, Nat.factorial_succ (n+1), Nat.factorial_succ n]
      simp only [Nat.cast_mul]
      rw [← mul_assoc, mul_assoc _ (n.factorial : K), mul_comm _ ((n.factorial:K)*(a:K)),
        mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (Nat.cast_ne_zero.mpr (by omega))), mul_one]
    have hm := S.mul_mem (S.mul_mem (nat_mem S n.factorial) (nat_mem S a)) (S.neg_mem (hf (n+2)))
    rw [← he] at hm
    rw [Q484.HeightDisk.sigmaLog_coeff,pow_succ _ d,div_eq_mul_inv]
    convert hm using 1 <;> ring

theorem exp_clear (hf : psiDoubleClear S b d f) (h0 : constantCoeff f = 0) :
    psiDoubleClear S b (d+1) (hExpSeries f) := by
  intro n
  rw [hExpSeries_coeff h0, Finset.mul_sum]
  refine S.sum_mem fun k hk => ?_
  have hkn := Finset.mem_range.mp hk
  obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial (show k ≤ 2*n by omega)
  have hne : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have he : ((2*n).factorial : K) * (k.factorial : K)⁻¹ = (a:K) := by
    rw [ha, Nat.cast_mul, mul_comm (k.factorial : K), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hm := S.mul_mem (nat_mem S a) (hf.pow k n)
  rw [← he] at hm
  rw [pow_succ, div_eq_mul_inv]
  convert hm using 1 <;> ring

theorem sigmaExp (hf : psiDoubleClear S b d f) :
    constantCoeff (hExpSeries (Q484.HeightDisk.sigmaLog f)) = 1 ∧
    psiDoubleClear S b (d+2) (hExpSeries (Q484.HeightDisk.sigmaLog f)) :=
  ⟨hExpSeries_constant (Q484.HeightDisk.sigmaLog_constantCoeff f),
    hf.sigmaLog.exp_clear (Q484.HeightDisk.sigmaLog_constantCoeff f)⟩

#print axioms sigmaExp
end Q484.Signed.Direct.psiDoubleClear
