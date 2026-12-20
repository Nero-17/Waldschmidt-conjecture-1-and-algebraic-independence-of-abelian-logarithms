import Q484.Crystal.ExceptionFourPowersCoeff

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [CharZero K] [DecidableEq I]
local notation "P" => MvPolynomial (I × Fin 2) K

theorem fourLeakPowerReplace (W : Submodule K P) (t : I → ℕ)
    (d : I × Fin 2 →₀ ℕ) (hd : ∀ i, d (i,0) + d (i,1) = t i)
    (s : Finset I) (z : P)
    (h : ∀ a : I → K, z * (∏ i ∈ s, (C (a i) * X (i,0) + X (i,1)) ^ t i) ∈ W) :
    z * (∏ i ∈ s, X (i,0)^d (i,0) * X (i,1)^d (i,1)) ∈ W := by
  induction s using Finset.induction_on generalizing z with
  | empty => simpa using h 0
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, mul_left_comm]
    let w : P := ∏ j ∈ s, X (j,0)^d (j,0) * X (j,1)^d (j,1)
    have e : z * w * (X (i,0)^d (i,0) * X (i,1)^(t i-d (i,0))) ∈ W := by
      apply fourLeakPowerPair W _ _ _ _ _ (by have := hd i; omega)
      intro b
      rw [mul_right_comm]
      apply ih
      intro a
      have ha := h (Function.update a i b)
      rw [Finset.prod_insert hi, Function.update_self, ← mul_assoc] at ha
      have he : (∏ j ∈ s, (C (Function.update a i b j) * X (j,0) + X (j,1) : P)^t j) =
          ∏ j ∈ s, (C (a j) * X (j,0) + X (j,1) : P)^t j := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact hi hj)]
      rw [he] at ha
      exact ha
    rw [show t i - d (i,0) = d (i,1) by have := hd i; omega, mul_comm] at e
    exact e

variable [Fintype I]

theorem fourLeakPure_span {t : I → ℕ} {f : P} (hf : FourEulerHom t f) :
    f ∈ Submodule.span K (Set.range (fourLeakPure (K := K) t)) := by
  let W := Submodule.span K (Set.range (fourLeakPure (K := K) t))
  rw [f.as_sum]
  refine W.sum_mem fun d hd => ?_
  have h : ∀ a : I → K,
      (1 : P) * (∏ i, (C (a i) * X (i,0) + X (i,1)) ^ t i) ∈ W := by
    intro a
    apply Submodule.subset_span
    refine ⟨fun p => if p.2 = 0 then a p.1 else 1, ?_⟩
    simp [fourLeakPure]
  have hprod := fourLeakPowerReplace W t d (hf d hd) Finset.univ 1 h
  rw [one_mul] at hprod
  have he : (∏ p : I × Fin 2, (X p : P)^d p) = monomial d 1 := by
    rw [MvPolynomial.prod_X_pow]
    congr 2
    ext p
    simp
  rw [Fintype.prod_prod_type] at he
  simp only [Fin.prod_univ_two] at he
  rw [he] at hprod
  simpa [MvPolynomial.smul_eq_C_mul, C_mul_monomial] using W.smul_mem (MvPolynomial.coeff d f) hprod

#print axioms fourLeakPowerReplace
#print axioms fourLeakPure_span
end
end Q484.Crystal

