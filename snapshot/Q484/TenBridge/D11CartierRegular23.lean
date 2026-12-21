import Q484.TenBridge.D11Cartier23

namespace Q484.TenBridge
open MvPolynomial
noncomputable section

private def d11Drop23 : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  aeval (fun i : Fin 2 => if i = 0 then 0 else X i)

private theorem d11DropDiv23 (f : MvPolynomial (Fin 2) ℚ) :
    X 0 ∣ f - d11Drop23 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [d11Drop23]
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f i hf =>
    rw [map_mul]
    by_cases hi : i = 0
    · subst i
      have h : d11Drop23 (X 0) = 0 := by simp [d11Drop23]
      rw [h, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · have h : d11Drop23 (X i) = X i := by simp [d11Drop23, hi]
      rw [h, ← sub_mul]
      exact dvd_mul_of_dvd_left hf _

theorem d11OriginRegular23 (x : D11Ring) (hx : d11Var 0 * x = 0) : x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk d11Ideal (X 0 * f) = 0 at hx
  have hd : d11Relation ∣ X 0 * f :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  obtain ⟨g, hg⟩ := hd
  have he := congrArg d11Drop23 hg
  have h0 : d11Drop23 (X 0) = 0 := by simp [d11Drop23]
  have hr : d11Drop23 d11Relation = X 1 := by
    simp [d11Relation, d11Drop23]
  rw [map_mul, map_mul, h0, zero_mul, hr] at he
  have hz : d11Drop23 g = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left (X_ne_zero _)
  have hdiv := d11DropDiv23 g
  rw [hz, sub_zero] at hdiv
  obtain ⟨q, rfl⟩ := hdiv
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨q, mul_left_cancel₀ (X_ne_zero (0 : Fin 2)) ?_⟩
  rw [hg, mul_left_comm d11Relation]

theorem d11OriginCartier23 :
    ∃ t : D11Ring, Ideal.span ({d11Var 0, d11Var 1} : Set D11Ring) =
      Ideal.span ({t} : Set D11Ring) ∧ ∀ x, t * x = 0 → x = 0 :=
  ⟨d11Var 0, d11OriginPrincipal23, d11OriginRegular23⟩

#print axioms d11OriginCartier23
end
end Q484.TenBridge
