import Mathlib
namespace Q484.HeightDisk
open PowerSeries

variable {K : Type*} [Field K] [CharZero K]

private theorem flow_congr (n : ℕ) (V A B : PowerSeries K)
    (h : ∀ i < n, coeff i A = coeff i B) :
    coeff n (subst (X*A) V) = coeff n (subst (X*B) V) := by
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    have ha := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*A) = 0 by simp)
    have hb := HasSubst.of_constantCoeff_zero' (show constantCoeff (X*B) = 0 by simp)
    have hc (U : PowerSeries K) (hu : HasSubst (X*U)) (a : K) :
        substAlgHom hu (C a) = C a := (substAlgHom hu).commutes a
    rw [eq_X_mul_shift_add_const V, ← coe_substAlgHom ha, ← coe_substAlgHom hb,
      map_add (substAlgHom ha), map_add (substAlgHom hb), hc, hc, map_mul, map_mul, substAlgHom_X, substAlgHom_X,
      coe_substAlgHom ha, coe_substAlgHom hb, map_add, map_add,
      mul_assoc, mul_assoc X B]
    congr 1
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
      rw [h j.1 (by omega), ih j.2 (by omega) _ (fun i hi => h i (by omega))]

theorem formalFlowExists (V : PowerSeries K) :
    ∃ T : PowerSeries K, derivative (X*T) = PowerSeries.subst (X*T) V := by
  classical
  let F (A : PowerSeries K) := PowerSeries.mk fun n =>
    coeff n (subst (X*A) V) / ((n : K) + 1)
  have same (i : ℕ) (A B : PowerSeries K) (h : ∀ j < i, coeff j A = coeff j B) :
      coeff i (F A) = coeff i (F B) := by
    simp only [F, coeff_mk, flow_congr i V A B h]
  have stable (i m : ℕ) (hm : i < m) :
      coeff i (F^[m] 0) = coeff i (F^[i+1] 0) := by
    induction i using Nat.strong_induction_on generalizing m with
    | ind i ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply' F i]
        apply same
        intro j hj
        exact (ih j hj m (by omega)).trans (ih j hj i hj).symm
  let T := PowerSeries.mk fun n => coeff n (F^[n+1] 0)
  have fix : T = F T := by
    ext n
    unfold T
    rw [coeff_mk, Function.iterate_succ_apply']
    apply same
    intro j hj
    rw [coeff_mk]
    exact stable j n hj
  refine ⟨T, ?_⟩
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  have e := congrArg (coeff n) fix
  change coeff n T = coeff n (F T) at e
  simp only [F, coeff_mk] at e
  rw [e, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

theorem formalFlow_unique (V A B : PowerSeries K)
    (ha : derivative (X*A) = PowerSeries.subst (X*A) V)
    (hb : derivative (X*B) = PowerSeries.subst (X*B) V) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := flow_congr n V A B ih
    rw [← ha,← hb,coeff_derivative,coeff_derivative,coeff_succ_X_mul,coeff_succ_X_mul] at h
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n:K)+1 ≠ 0) h

#print axioms formalFlowExists
#print axioms formalFlow_unique
end Q484.HeightDisk


