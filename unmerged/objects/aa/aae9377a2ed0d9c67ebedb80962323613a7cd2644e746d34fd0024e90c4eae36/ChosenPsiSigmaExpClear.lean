import Q484.HeightFull.ChosenPsiSigmaLogClear
import Q484.HeightFull.ChosenPsiJetClear
import Q484.HeightGrid.HExp

namespace Q484.Signed.Direct
open PowerSeries Q484.HeightGrid
variable {K : Type*} [Field K] [CharZero K] {S : Subring K} {b d : ℕ} {f : PowerSeries K}
private theorem psi_field_exp_coeff (h0 : constantCoeff f = 0) (n : ℕ) :
    coeff n ((PowerSeries.exp K).subst f) =
      ∑ k ∈ Finset.range (n + 1), coeff n (f ^ k) / (k.factorial : K) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h0)]
  have he (k : ℕ) : coeff k (PowerSeries.exp K) • coeff n (f ^ k) =
      coeff n (f ^ k) / (k.factorial : K) := by
    rw [coeff_exp, smul_eq_mul, map_div₀, map_one, map_natCast, one_div, div_eq_mul_inv,
      mul_comm]
  simp only [he]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change k ∈ Finset.range (n + 1)
  rw [Finset.mem_range]
  by_contra! h
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr h0
  apply hk
  simp [hu, mul_pow, coeff_X_pow_mul', show ¬ k ≤ n by omega]

theorem psi_field_exp_clear (h0 : constantCoeff f = 0) (hf : psiJetClear S b d f) :
    psiJetClear S b (d+1) ((PowerSeries.exp K).subst f) := by
  intro n
  rw [psi_field_exp_coeff h0, Finset.mul_sum]
  refine S.sum_mem fun k hk => ?_
  obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hne : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have he : (n.factorial : K) * (k.factorial : K)⁻¹ = (a:K) := by
    rw [ha, Nat.cast_mul, mul_comm (k.factorial : K), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hm := S.mul_mem (psiJetClear.nat_mem S a) (hf.pow k n)
  rw [← he] at hm
  rw [pow_succ, div_eq_mul_inv]
  convert hm using 1 <;> ring

theorem psi_field_exp_constant (h0 : constantCoeff f = 0) :
    constantCoeff ((PowerSeries.exp K).subst f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, psi_field_exp_coeff h0]
  simp

theorem psi_hExpSeries_clear {L : Type*} [NormedField L] [CharZero L]
    {A : Subring L} {P : PowerSeries L} (h0 : constantCoeff P = 0)
    (hp : psiJetClear A b d P) :
    constantCoeff (hExpSeries P) = 1 ∧ psiJetClear A b (d+1) (hExpSeries P) :=
  ⟨hExpSeries_constant h0, psi_field_exp_clear h0 hp⟩

theorem psiJetClear.sigmaExp {L : Type} [NormedField L] [CharZero L]
    {A : Subring L} {P : PowerSeries L} (hp : psiJetClear A b d P) :
    constantCoeff (hExpSeries (Q484.HeightDisk.sigmaLog P)) = 1 ∧
      psiJetClear A b (d+2) (hExpSeries (Q484.HeightDisk.sigmaLog P)) :=
  psi_hExpSeries_clear (Q484.HeightDisk.sigmaLog_constantCoeff P) hp.sigmaLog

#print axioms psiJetClear.sigmaExp
#print axioms psi_field_exp_clear
#print axioms psi_field_exp_constant
#print axioms psi_hExpSeries_clear
end Q484.Signed.Direct

