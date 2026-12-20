import Q484.HeightFull.ChosenPsiJetClear
import Q484.SignedFull.DirectPsiExp

namespace Q484.Signed.Direct
open MvPolynomial
variable {V W F : Type} [Field F] [CharZero F]
  {S : Subring (MvPolynomial V (MvPolynomial W F))} {b d : ℕ}
  {P : PowerSeries (MvPolynomial V (MvPolynomial W F))}

set_option maxHeartbeats 1200000 in
theorem psiExp_clear (h0 : PowerSeries.constantCoeff P = 0) (hp : psiJetClear S b d P) :
    psiJetClear S b (d+1) (psiExp P) := by
  intro n
  rw [psiExp_coeff P h0, Finset.mul_sum]
  refine S.sum_mem fun k hk => ?_
  obtain ⟨a,ha⟩ := Nat.factorial_dvd_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have he : (n.factorial : MvPolynomial V (MvPolynomial W F)) *
      C (C ((k.factorial : F)⁻¹)) = (a : MvPolynomial V (MvPolynomial W F)) := by
    have hne : (k.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have ht : (n.factorial : F) * (k.factorial : F)⁻¹ = (a:F) := by
      rw [ha, Nat.cast_mul, mul_comm (k.factorial : F), mul_assoc, mul_inv_cancel₀ hne, mul_one]
    simpa only [map_mul, map_natCast] using congrArg
      (fun x : F => (C (C x) : MvPolynomial V (MvPolynomial W F))) ht
  have haS : (a : MvPolynomial V (MvPolynomial W F)) ∈ S := by
    clear ha he
    induction a with
    | zero => rw [Nat.cast_zero]; exact S.zero_mem
    | succ a ih => rw [Nat.cast_succ]; exact S.add_mem ih S.one_mem
  have hmem := S.mul_mem haS (hp.pow k n)
  rw [← he] at hmem
  rw [pow_succ]
  convert hmem using 1
  ring

theorem psiInverse_clear (i : V) (hi : MvPolynomial.X i ∈ S) (hp : psiJetClear S b d P) :
    psiJetClear S b d (psiInverse i P) := by
  intro h
  rw [psiInverse_cut i P h h le_rfl]
  refine psiJetClear.sum (Finset.range h)
    (fun n => -(PowerSeries.C ((X i)^(n+1)) * (PowerSeries.X^(n+1) * P^n))) ?_ h
  intro n _
  exact ((psiJetClear.C (b:=b) (d:=d) (S.pow_mem hi (n+1))).mul
    (((psiJetClear.X S b d).pow (n+1)).mul (hp.pow n))).neg

#print axioms psiExp_clear
#print axioms psiInverse_clear
end Q484.Signed.Direct



