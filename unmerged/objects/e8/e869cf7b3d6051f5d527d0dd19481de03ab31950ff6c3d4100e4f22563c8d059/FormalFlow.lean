import Q484.HeightDisk.UnitOps

namespace Q484.HeightDisk
open PowerSeries

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]

theorem formalFlow (V T : PowerSeries K) (hv : UnitBound 1 V)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) V) :
    constantCoeff T = 1 ∧ 2 * coeff 1 T = coeff 1 V ∧
      ∀ n : ℕ, ‖((n+1).factorial : K) * coeff n T‖ ≤ 1 := by
  have hz : constantCoeff (X*T) = 0 := by simp
  have hs := HasSubst.of_constantCoeff_zero' hz
  have cc (g : PowerSeries K) : constantCoeff (subst (X*T) g) = constantCoeff g := constantCoeff_subst_of_constantCoeff_zero hz g
  have chain (f : PowerSeries K) :
      derivative (subst (X*T) f) = subst (X*T) (derivative f * V) := by
    rw [derivative_subst hs, hflow, ← coe_substAlgHom hs, map_mul]
  have step (f : PowerSeries K) (n : ℕ) :
      (n.factorial : K) * coeff n (derivative f) =
        ((n+1).factorial : K) * coeff (n+1) f := by
    rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring
  have hv' (n : ℕ) : ‖coeff n V‖ ≤ 1 := by simpa using hv.2 n
  have bound (n : ℕ) (f : PowerSeries K) (hf : ∀ i, ‖coeff i f‖ ≤ 1) :
      ‖(n.factorial : K) * coeff n (subst (X*T) f)‖ ≤ 1 := by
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
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      intro j _
      rw [coeff_derivative, norm_mul, norm_mul]
      have hj := IsUltrametricDist.norm_natCast_le_one K (j.1+1)
      rw [Nat.cast_succ] at hj
      exact mul_le_one₀ (mul_le_one₀ (by first | apply hf | exact hj)
        (norm_nonneg _) (by first | apply hf | exact hj)) (norm_nonneg _) (hv' _)
  refine ⟨?_, ?_, fun n => ?_⟩
  · have h := congrArg (coeff 0) hflow
    rw [coeff_derivative, coeff_succ_X_mul, coeff_zero_eq_constantCoeff,
      coeff_zero_eq_constantCoeff, cc, hv.1] at h
    simpa using h
  · have h := congrArg (coeff 1) hflow
    have h' := congrArg (coeff 0) (chain V)
    rw [coeff_derivative, coeff_zero_eq_constantCoeff,
      cc, map_mul, hv.1, mul_one,
      ← coeff_zero_eq_constantCoeff, coeff_derivative] at h'
    rw [coeff_derivative, coeff_succ_X_mul] at h
    norm_num at h h'
    exact h.trans h'
  · have h := bound n V hv'
    rw [← hflow, step, coeff_succ_X_mul] at h
    exact h

end Q484.HeightDisk

