import Q484.Division.Bounds
namespace Q484.JointCrystal
open Filter Q484.Division

theorem manyPairPrice (k b : ℕ) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ C * ((m ^ k : ℕ):ℝ)^b →
      Module.finrank ℚ F ≤ m^(k*b+1) ∧
      |(NumberField.discr F : ℝ)| ≤ ((m : ℝ)^(k*b+1))^(Module.finrank ℚ F) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with m hm
  intro F _ _ h
  have hsum : (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ (m:ℝ)^(k*b+1) := by
    refine h.trans ?_
    rw [Nat.cast_pow, pow_succ, pow_mul, mul_comm _ (m:ℝ)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  constructor
  · have hd := (le_add_of_nonneg_right (rootDiscr_nonneg F)).trans hsum
    exact_mod_cast hd
  · have hr := (le_add_of_nonneg_left (Nat.cast_nonneg (Module.finrank ℚ F))).trans hsum
    refine le_trans ?_ (pow_le_pow_left₀ (rootDiscr_nonneg F) hr (Module.finrank ℚ F))
    have hd : (Module.finrank ℚ F:ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos.ne')
    change _ ≤ (|(NumberField.discr F : ℝ)| ^ (1 / (Module.finrank ℚ F:ℝ))) ^ (Module.finrank ℚ F)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hd, Real.rpow_one]

#print axioms manyPairPrice
end Q484.JointCrystal

