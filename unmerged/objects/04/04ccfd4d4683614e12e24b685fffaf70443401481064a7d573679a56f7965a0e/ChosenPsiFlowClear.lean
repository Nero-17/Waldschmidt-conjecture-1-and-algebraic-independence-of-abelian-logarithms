import Q484.HeightFull.ChosenPsiJetClear
import Q484.HeightDisk.FormalFlow
namespace Q484.Signed.Direct
open PowerSeries
variable {K : Type} [Field K] [CharZero K] (S : Subring K) (V T : PowerSeries K)
    (hv : ∀ n, coeff n V ∈ S) (hflow : derivative (X*T) = PowerSeries.subst (X*T) V)
include hv hflow

theorem psi_flow_subst_clear (f : PowerSeries K) (hf : ∀ n, coeff n f ∈ S)
    (n : ℕ) : (n.factorial : K) * coeff n (subst (X*T) f) ∈ S := by
  have hz : constantCoeff (X*T) = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hz
  have cc (g : PowerSeries K) : constantCoeff (subst (X*T) g) = constantCoeff g := constantCoeff_subst_of_constantCoeff_zero hz g
  have chain (g : PowerSeries K) :
      derivative (subst (X*T) g) = subst (X*T) (derivative g * V) := by
    rw [derivative_subst hs, hflow, ← coe_substAlgHom hs, map_mul]
  have step (g : PowerSeries K) (k : ℕ) :
      (k.factorial : K) * coeff k (derivative g) =
        ((k+1).factorial : K) * coeff (k+1) g := by
    rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring
  induction n generalizing f with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, coeff_zero_eq_constantCoeff,
      cc]
    simpa only [coeff_zero_eq_constantCoeff] using hf 0
  | succ n ih =>
    rw [← step, chain]
    apply ih
    intro i
    rw [coeff_mul]
    refine S.sum_mem fun j _ => S.mul_mem ?_ (hv _)
    rw [coeff_derivative]
    exact S.mul_mem (hf _) (S.add_mem (psiJetClear.nat_mem S _) S.one_mem)

theorem psi_flow_clear (n : ℕ) : ((n+1).factorial : K) * coeff n T ∈ S := by
  have h := psi_flow_subst_clear S V T hv hflow V hv n
  rw [← hflow, coeff_derivative, coeff_succ_X_mul] at h
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  convert h using 1
  ring

#print axioms psi_flow_subst_clear
#print axioms psi_flow_clear
end Q484.Signed.Direct

