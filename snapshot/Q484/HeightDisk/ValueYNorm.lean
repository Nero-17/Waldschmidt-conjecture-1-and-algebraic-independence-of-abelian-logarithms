import Q484.HeightGrid.HJet

namespace Q484.HeightDisk

theorem valueYNorm {K : Type} [NormedField K] (q x y t : K)
    (hty : t * y = -x) (ht : ‖t‖ = ‖q‖) (hx : ‖x‖ = (‖q‖ ^ 2)⁻¹)
    (hne : q ≠ 0) :
    ‖y‖ = (‖q‖ ^ 3)⁻¹ ∧ y ≠ 0 ∧ t = -x / y ∧ ‖-1 / y‖ = ‖q‖ ^ 3 := by
  have hq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hy : ‖y‖ = (‖q‖ ^ 3)⁻¹ := by
    apply mul_left_cancel₀ hq
    calc
      ‖q‖ * ‖y‖ = (‖q‖ ^ 2)⁻¹ := by rw [← ht, ← norm_mul, hty, norm_neg, hx, ht]
      _ = ‖q‖ * (‖q‖ ^ 3)⁻¹ := by field_simp
  have hny : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact inv_ne_zero (pow_ne_zero 3 hq))
  refine ⟨hy, hny, (eq_div_iff hny).mpr hty, ?_⟩
  rw [norm_div, norm_neg, norm_one, hy, one_div, inv_inv]

#print axioms valueYNorm
end Q484.HeightDisk
