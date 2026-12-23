import JActualNative17HPDeriv
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]

theorem hpZ_curve_descent (g₂ g₃ : K) :
    let F : MvPolynomial (Fin 3) K := X 1 ^ 2 - 4 * X 0 ^ 3 + C g₂ * X 0 + C g₃
    hpZ g₂ F = 0 ∧
    ∀ n : ℕ, ∀ P Q : MvPolynomial (Fin 3) K,
      P - Q ∈ Ideal.span {F} →
      (hpZ g₂)^[n] P - (hpZ g₂)^[n] Q ∈ Ideal.span {F} := by
  intro F
  have hC (a : K) : hpZ g₂ (C a) = 0 := (hpZ g₂).map_algebraMap a
  have hhalf : C g₂ = 2 * (C (g₂ / 2) : MvPolynomial (Fin 3) K) := by
    rw [← map_ofNat C 2, ← map_mul, mul_div_cancel₀ _ (by norm_num : (2 : K) ≠ 0)]
  have hf : hpZ g₂ F = 0 := by
    have h4 : hpZ g₂ 4 = 0 := by
      simpa only [map_ofNat] using hC 4
    unfold F
    simp only [map_add, map_sub, pow_succ, pow_zero, one_mul, hpZ_mul, hC, h4, hpZ_X, hpZ_Y]
    rw [hhalf]
    ring
  refine ⟨hf, ?_⟩
  intro n P Q h
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub]
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp ih
    rw [hr,hpZ_mul,hf,mul_zero,add_zero]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

end
end Q484.Native1421
