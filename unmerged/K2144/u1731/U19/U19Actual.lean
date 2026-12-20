import Mathlib

namespace Q484.U19Actual

theorem rational_annihilator_conjugates {K I : Type*} [Field K] [CharZero K]
    [Fintype I] (c : I → ℚ) (S : Set (I → K)) :
    (∀ x ∈ S, ∑ j, (c j : K) * x j = 0) ↔
    (∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ S, ∑ j, (c j : K) * σ (x j) = 0) := by
  constructor
  · intro h σ x hx
    simpa only [map_sum, map_mul, map_ratCast, map_zero] using congrArg σ (h x hx)
  · intro h
    exact h (AlgEquiv.refl)

theorem point_nagell_input :
    (75 / 8 : ℚ)^2 = (25 / 4 : ℚ)^3 - 25 * (25 / 4 : ℚ) ∧
    ¬ ∃ z : ℤ, (z : ℚ) = 25 / 4 := by
  constructor
  · norm_num
  · rintro ⟨z, h⟩
    have hz : z * 4 = 25 := by exact_mod_cast (eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)).mp h
    omega

theorem iota_on_curve {K : Type*} [Field K] (i x y : K) (hi : i^2 = -1)
    (h : y^2 = x^3 - 25*x) :
    (i*y)^2 = (-x)^3 - 25*(-x) ∧ -(-x) = x ∧ i*(i*y) = -y ∧
    (-1 : K) / i = i := by
  have hn : i ≠ 0 := by
    intro e
    simp [e] at hi
  refine ⟨?_, neg_neg x, ?_, ?_⟩
  · rw [mul_pow, hi, h]
    ring
  · rw [← mul_assoc, ← pow_two, hi, neg_one_mul]
  · rw [div_eq_iff hn, ← pow_two, hi]

theorem iota_integral_relation {G : Type*} [AddCommGroup G] (f : G →+ G) (P : G)
    (hf : f (f P) = -P) (hp : ∀ z : ℤ, z • P = 0 → z = 0)
    (a b : ℤ) (h : a • P + b • f P = 0) : a = 0 ∧ b = 0 := by
  have h' := congrArg f h
  simp only [map_add, map_zsmul, hf, map_zero, smul_neg] at h'
  have hz : (a^2 + b^2) • P = 0 := by
    rw [add_smul, pow_two, pow_two, mul_smul, mul_smul]
    calc
      _ = a • (a • P + b • f P) - b • (a • f P + -(b • P)) := by
        rw [smul_add, smul_add, smul_neg, smul_comm a b (f P)]
        abel
      _ = 0 := by rw [h, h', smul_zero, smul_zero, sub_zero]
  have he := hp _ hz
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

end Q484.U19Actual
