import Q484.HeightComplex.BadRows

namespace Q484.Height

/-- With the mesh below the tube width, the boundary term determines
the exponent. The constants do not depend on the embedding or the level. -/
theorem bad_complex_scale {R ε C B : ℝ} {N J c : ℕ}
    (hR : 1 ≤ R) (hc : 50 ≤ c) (hε : ε = (R^c)⁻¹)
    (mesh : (N : ℝ)⁻¹ ≤ ε) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    B*ε + J*(16*C*ε + (N : ℝ)⁻¹)^2 ≤
      (B + J*(16*C+1)^2) * (R^50)⁻¹ := by
  have hr : 0 < R := by linarith
  have he : 0 < ε := hε.symm ▸ (by positivity : 0 < (R^c)⁻¹)
  have he1 : ε ≤ 1 := by
    rw [hε]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
  have he2 : ε ≤ (R^50)⁻¹ := by
    rw [hε]
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hR hc)
  have h : 16*C*ε + (N : ℝ)⁻¹ ≤ (16*C+1)*ε := by linarith
  calc
    _ ≤ B*ε + J*((16*C+1)*ε)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
        (Nat.cast_nonneg _))
    _ = B*ε + J*(16*C+1)^2*ε^2 := by ring
    _ ≤ B*ε + J*(16*C+1)^2*ε := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by nlinarith : ε^2 ≤ ε) (by positivity))
    _ = (B + J*(16*C+1)^2)*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he2 (by positivity)

end Q484.Height
