import Mathlib

namespace Q484.U24SeparateDegrees
open MvPolynomial
noncomputable section
open scoped Classical

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable (p : MvPolynomial (Fin 2) k)

def E (m : Fin 2 →₀ ℕ) : (Fin 2 × Fin 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ij =>
    if ij.2 = 0 then m ij.1 else p.degreeOf ij.1 - m ij.1

@[simp] theorem E_zero (m : Fin 2 →₀ ℕ) (i : Fin 2) : E p m (i,0) = m i := by
  simp [E]

@[simp] theorem E_one (m : Fin 2 →₀ ℕ) (i : Fin 2) :
    E p m (i,1) = p.degreeOf i - m i := by
  simp [E]

theorem E_injective : Function.Injective (E p) := by
  intro m n h
  ext i
  simpa using congrArg (fun d : (Fin 2 × Fin 2) →₀ ℕ => d (i,0)) h

def Q : MvPolynomial (Fin 2 × Fin 2) k :=
  ∑ m ∈ p.support, monomial (E p m) (p.coeff m)

theorem support_Q : (Q p).support = p.support.image (E p) := by
  ext d
  rw [mem_support_iff, Q, coeff_sum, Finset.mem_image]
  constructor
  · intro h
    by_contra hn
    apply h
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [coeff_monomial, if_neg (show E p m ≠ d from fun e => hn ⟨m,hm,e⟩)]
  · rintro ⟨m,hm,rfl⟩
    rw [Finset.sum_eq_single_of_mem m hm, coeff_monomial, if_pos rfl]
    · exact mem_support_iff.mp hm
    · intro n _ hn
      rw [coeff_monomial, if_neg ((E_injective p).ne hn)]

theorem Q_ne_zero (hp : p ≠ 0) : Q p ≠ 0 := by
  rw [← support_nonempty, support_Q]
  exact (support_nonempty.mpr hp).image _

theorem row_degree {d : (Fin 2 × Fin 2) →₀ ℕ} (hd : d ∈ (Q p).support)
    (i : Fin 2) : d (i,0) + d (i,1) = p.degreeOf i := by
  rw [support_Q] at hd
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hd
  rw [E_zero, E_one, Nat.add_sub_of_le (monomial_le_degreeOf i hm)]

theorem weighted_row (i : Fin 2) :
    IsWeightedHomogeneous (fun a : Fin 2 × Fin 2 => if a.1 = i then 1 else (0 : ℕ))
      (Q p) (p.degreeOf i) := by
  intro d hd
  have h := row_degree p (mem_support_iff.mpr hd) i
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type]
  fin_cases i <;> simp [Fin.sum_univ_two, smul_eq_mul] at h ⊢ <;> exact h

theorem homogeneous : (Q p).IsHomogeneous (p.degreeOf 0 + p.degreeOf 1) := by
  intro d hd
  have h := row_degree p (mem_support_iff.mpr hd)
  change Finsupp.weight (fun _ : Fin 2 × Fin 2 => (1 : ℕ)) d = _
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, h]

theorem evaluate (x : Fin 2 × Fin 2 → K) (hx : ∀ i, x (i,1) ≠ 0) :
    aeval x (Q p) = (∏ i, x (i,1) ^ p.degreeOf i) *
      aeval (fun i => x (i,0) / x (i,1)) p := by
  conv_rhs => rhs; rw [← p.support_sum_monomial_coeff, map_sum]
  rw [Q, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type, mul_left_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : x (i,1) ^ p.degreeOf i =
      x (i,1) ^ (p.degreeOf i - m i) * x (i,1) ^ m i := by
    rw [← pow_add, Nat.sub_add_cancel (monomial_le_degreeOf i hm)]
  rw [Fin.prod_univ_two, E_zero, E_one, div_pow, he]
  have hi := hx i
  field_simp <;> ring

#print axioms E_injective
#print axioms support_Q
#print axioms Q_ne_zero
#print axioms weighted_row
#print axioms homogeneous
#print axioms evaluate
end
end Q484.U24SeparateDegrees
