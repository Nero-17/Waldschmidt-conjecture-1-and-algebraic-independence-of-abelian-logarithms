import Q484.Scales.Simultaneous

namespace Q484.JointCrystal
open Q484.Scales Filter

theorem manyPairDyadicPrice (dPhys b₀ cc : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ D : ℕ,
    let pack := precision 0 m D
    let C₀ := ((dPhys+9+b₀+50:ℕ):ℝ)
    let Cdel := 1 + 2 * ((cc+2 : ℕ) : ℝ)
    (m:ℝ) ≤ pack ∧ pack * smoothR m^(dPhys+9+b₀+50) ≤ (m:ℝ)^2 ∧
    ((dPhys+9+b₀+50:ℕ):ℝ) ≤ C₀ ∧ 1 + 2 * ((cc+2 : ℕ) : ℝ) ≤ Cdel*smoothR m := by
  have ho := exp_little (F := smoothR) (G := fun m => (m:ℝ))
    (Eventually.of_forall smoothR_pos) tendsto_natCast_atTop_atTop smooth_log_nat
    ((dPhys+9+b₀+50:ℕ):ℝ) zero_lt_one
  filter_upwards [ho.def zero_lt_one, smooth_top.eventually (eventually_ge_atTop 1)] with m hm hr
  intro D pack C₀ Cdel
  have he : pack = (m:ℝ) := by simp only [pack,precision,mul_zero,Real.rpow_zero,mul_one]
  refine ⟨he.ge,?_,le_rfl,le_mul_of_one_le_right (by positivity) hr⟩
  rw [he,pow_two]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (smoothR_pos m).le (dPhys+9+b₀+50)),
    abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)] using hm

#print axioms manyPairDyadicPrice
end Q484.JointCrystal
