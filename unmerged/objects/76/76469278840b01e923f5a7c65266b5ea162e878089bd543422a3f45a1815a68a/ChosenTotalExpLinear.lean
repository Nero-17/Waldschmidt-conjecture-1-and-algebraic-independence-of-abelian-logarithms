import Q484.HeightFull.ChosenTotalExpValue
import Q484.HeightFull.ChosenPowerExp
namespace Q484.HeightGrid
open MvPowerSeries Q484.Signed.Direct
variable {K : Type} [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 750000

theorem chosenTotalExpLinear (u : Fin d → K) :
    chosenTotalExpValue (∑ j, C (u j) * X j) = finalJetExp u := by
  let A := ∑ j, C (u j) * X j
  have ha (j : Fin d) : pderiv j A = C (u j) := by
    simp [A,pderiv_X,pderiv_C,Derivation.leibniz,smul_eq_mul,Pi.single_apply]
  have hd (j : Fin d) (m : Fin d →₀ ℕ) (n : ℕ) :
      ((↑(n+1).factorial : K)⁻¹ * coeff (m + Finsupp.single j 1) (A^(n+1))) *
        ((m j : K)+1) = u j * ((↑n.factorial : K)⁻¹ * coeff m (A^n)) := by
    rw [mul_assoc,← coeff_pderiv,Derivation.leibniz_pow,ha]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel,← map_natCast (C (σ:=Fin d) (R:=K))]
    rw [coeff_C_mul,mul_comm (A^n),coeff_C_mul,Nat.factorial_succ,Nat.cast_mul]
    have hn : ((n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  apply MvPowerSeries.ext
  intro m
  change (∑' n : ℕ, (↑n.factorial : K)⁻¹ * coeff m (A^n)) = coeff m (finalJetExp u)
  suffices HasSum (fun n : ℕ => (↑n.factorial : K)⁻¹ * coeff m (A^n))
      (coeff m (finalJetExp u)) from this.tsum_eq
  induction m using Finsupp.induction with
  | zero =>
    have hA : constantCoeff A = 0 := by simp [A]
    convert hasSum_single (f := fun n : ℕ => (↑n.factorial : K)⁻¹ * coeff 0 (A^n)) 0
      (fun n hn => by rw [coeff_zero_eq_constantCoeff,map_pow,hA,zero_pow hn,mul_zero]) using 1
    simp [finalJetExp_coeff]
  | single_add j a m hj ha' ih =>
    clear hj ha'
    induction a with
    | zero => simpa using ih
    | succ a ia =>
      let k := Finsupp.single j a + m
      have hh : HasSum (fun n : ℕ => (↑n.factorial : K)⁻¹ * coeff k (A^n))
          (coeff k (finalJetExp u)) := ia
      have he : HasSum (fun n : ℕ => ((↑(n+1).factorial : K)⁻¹ *
          coeff (k + Finsupp.single j 1) (A^(n+1))) * ((k j : K)+1))
          (coeff (k + Finsupp.single j 1) (finalJetExp u) * ((k j : K)+1)) := by
        rw [← coeff_pderiv,chosenPowerExp,coeff_C_mul]
        simp only [hd]
        exact hh.mul_left _
      have hn : (k j : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k j)
      rw [show Finsupp.single j (a+1) + m = k + Finsupp.single j 1 by
        rw [Finsupp.single_add]; unfold k; ac_rfl]
      rw [← hasSum_nat_add_iff' 1]
      have hk : k + Finsupp.single j 1 ≠ 0 := by simp
      simp only [Finset.range_one,Finset.sum_singleton,pow_zero,coeff_one,if_neg hk,
        if_neg (Ne.symm hk),mul_zero,sub_zero]
      simpa only [mul_inv_cancel_right₀ hn] using he.mul_right (((k j : K)+1)⁻¹)
#print axioms chosenTotalExpLinear
end Q484.HeightGrid
