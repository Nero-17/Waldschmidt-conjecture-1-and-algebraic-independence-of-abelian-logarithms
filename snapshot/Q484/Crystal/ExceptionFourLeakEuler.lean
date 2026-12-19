import Q484.Crystal.ExceptionFourEuler

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [DecidableEq I]
local notation "P" => MvPolynomial (I × Fin 2) K

def fourLeakEuler (i : I) (f : P) : P :=
  X (i,0) * pderiv (i,0) f + X (i,1) * pderiv (i,1) f

theorem fourLeakEuler_mul (i : I) (f g : P) :
    fourLeakEuler i (f*g) = fourLeakEuler i f * g + f * fourLeakEuler i g := by
  simp only [fourLeakEuler, Derivation.leibniz, smul_eq_mul]
  ring

private theorem fourLeakEuler_single (x : I × Fin 2) (d : I × Fin 2 →₀ ℕ) (a : K) :
    X x * pderiv x (monomial d a) = C (d x : K) * monomial d a := by
  rw [pderiv_monomial, C_mul_monomial]
  by_cases h : d x = 0
  · simp [h]
  have le : Finsupp.single x 1 ≤ d := by
    intro y
    by_cases hy : y = x
    · subst y; simpa using Nat.one_le_iff_ne_zero.mpr h
    · simp [Finsupp.single_apply,Ne.symm hy]
  rw [show (X x : P) = monomial (Finsupp.single x 1) 1 from rfl,
    monomial_mul_monomial, add_tsub_cancel_of_le le, one_mul]
  <;> simp [mul_comm]

theorem fourLeakEuler_coeff (i : I) (f : P) (d : I × Fin 2 →₀ ℕ) (hd : d ∈ f.support) :
    (fourLeakEuler i f).coeff d = ((d (i,0) + d (i,1) : ℕ) : K) * f.coeff d := by
  classical
  unfold fourLeakEuler
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, coeff_sum]
  rw [Finset.sum_eq_single_of_mem d hd]
  · rw [fourLeakEuler_single, fourLeakEuler_single, ← add_mul, ← map_add, coeff_C_mul,
      coeff_monomial, if_pos rfl, Nat.cast_add]
  · intro m _ h
    rw [fourLeakEuler_single, fourLeakEuler_single, ← add_mul, ← map_add, coeff_C_mul]
    simp [coeff_monomial,h,Ne.symm h]

variable [CharZero K]

/-- Exact support after dividing a multihomogeneous kernel by a nonzero
multihomogeneous divisor. Negative residual degree forces zero. -/
theorem fourLeakEuler_quotient {D Q : P} {r t : I → ℕ}
    (hn : D ≠ 0) (hD : FourEulerHom r D) (hP : FourEulerHom t (D*Q)) :
    FourEulerHom (t-r) Q ∧ (∀ i, t i < r i → Q = 0) := by
  have eq (i : I) : C (r i : K) * Q + fourLeakEuler i Q = C (t i : K) * Q := by
    have he : fourLeakEuler i (D*Q) = C (t i : K) * (D*Q) := by
      simpa only [fourLeakEuler,MvPolynomial.smul_eq_C_mul] using hP.euler i
    have e : fourLeakEuler i D = C (r i : K) * D := by
      simpa only [fourLeakEuler,MvPolynomial.smul_eq_C_mul] using hD.euler i
    rw [fourLeakEuler_mul,e] at he
    apply mul_left_cancel₀ hn
    linear_combination he
  have support (d : I × Fin 2 →₀ ℕ) (hd : d ∈ Q.support) (i : I) :
      r i + (d (i,0) + d (i,1)) = t i := by
    have e := congrArg (fun z : P => z.coeff d) (eq i)
    change (C (r i : K) * Q).coeff d + (fourLeakEuler i Q).coeff d =
      (C (t i : K) * Q).coeff d at e
    rw [coeff_C_mul, fourLeakEuler_coeff i Q d hd, coeff_C_mul, ← add_mul] at e
    have h := mul_right_cancel₀ (mem_support_iff.mp hd) e
    exact_mod_cast h
  refine ⟨fun d hd i => ?_, ?_⟩
  · have h := support d hd i
    rw [Pi.sub_apply]
    omega
  · intro i hi
    ext d
    change Q.coeff d = 0
    by_contra h
    have he := support d (mem_support_iff.mpr h) i
    omega

#print axioms fourLeakEuler_quotient
end
end Q484.Crystal
