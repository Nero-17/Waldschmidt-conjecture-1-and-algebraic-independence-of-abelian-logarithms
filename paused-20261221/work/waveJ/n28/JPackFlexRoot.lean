import N28LongDisk
namespace Q484.N28
open Polynomial
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem flex_root (a : K) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ r : K, 4*(3*r-(1+a))*(r*(r-1)*(r-a)) = (3*r^2-2*(1+a)*r+a)^2 ∧
      r*(r-1)*(r-a) ≠ 0 := by
  let p : K[X] := C 3 * X^4 - C (4*(1+a)) * X^3 + C (6*a)*X^2 - C (a^2)
  have hc : p.coeff 4 = 3 := by
    simp only [p,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
    norm_num
  have hd : p.degree ≠ 0 := by
    intro h
    have hx : p.degree < (4 : WithBot ℕ) := by rw [h]; norm_num
    have hz := coeff_eq_zero_of_degree_lt hx
    rw [hc] at hz
    norm_num at hz
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p hd
  change p.eval r = 0 at hr
  simp only [p,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X] at hr
  have hf : 4*(3*r-(1+a))*(r*(r-1)*(r-a)) = (3*r^2-2*(1+a)*r+a)^2 := by
    linear_combination hr
  refine ⟨r,hf,?_⟩
  intro hz
  rw [hz,mul_zero] at hf
  have hder := sq_eq_zero_iff.mp hf.symm
  rcases mul_eq_zero.mp hz with h|h
  · rcases mul_eq_zero.mp h with h|h
    · subst r
      exact ha (by simpa using hder)
    · have hr1 : r = 1 := sub_eq_zero.mp h
      subst r
      exact ha1 (by linear_combination -hder)
  · have hra : r = a := sub_eq_zero.mp h
    subst r
    have hp : a*(a-1) = 0 := by linear_combination hder
    exact ha1 (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha))

theorem flex_parameters (a : K) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ r s t u : K, t^2 = r*(r-1)*(r-a) ∧ 2*s*t = 3*r^2-2*(1+a)*r+a ∧
      s^2 = 3*r-(1+a) ∧ u^3 = 2*t ∧ u ≠ 0 := by
  obtain ⟨r,hr,hf⟩ := flex_root a ha ha1
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (r*(r-1)*(r-a)) (by decide : 0 < (2:ℕ))
  have ht0 : t ≠ 0 := by intro h; rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht; exact hf ht.symm
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (2*t) (by decide : 0 < (3:ℕ))
  have hn : 2*t ≠ 0 := mul_ne_zero (by norm_num) ht0
  refine ⟨r,(3*r^2-2*(1+a)*r+a)/(2*t),t,u,ht,?_,?_,hu,?_⟩
  · field_simp
  · rw [div_pow,← hr,← ht]
    field_simp
    <;> ring
  · intro h
    rw [h,zero_pow (by decide : (3:ℕ) ≠ 0)] at hu
    exact hn hu.symm
end Q484.N28
