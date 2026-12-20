import Q484.MovingCompare.OrbitRegisterField
namespace Q484.MovingCompare
open Q484.Division Filter

theorem chosenWaveField (BF : ℝ) (eF : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ BF*(m:ℝ)^eF →
      Module.finrank ℚ F ≤ m^(eF+1) ∧
      |(NumberField.discr F : ℝ)| ≤ ((m:ℝ)^(eF+1))^(Module.finrank ℚ F) ∧
      (Module.finrank ℚ F : ℝ) + rootDiscr F ≤ 1*(m:ℝ)^(eF+1) := by
  filter_upwards [orbit_register_field BF eF,eventually_ge_atTop ⌈BF⌉₊] with m field hm
  intro F _ _ hfield
  obtain ⟨hK,hdisc⟩ := field F hfield
  refine ⟨hK,hdisc,hfield.trans ?_⟩
  rw [one_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right ((Nat.le_ceil BF).trans (Nat.cast_le.mpr hm)) (by positivity)
#print axioms chosenWaveField
end Q484.MovingCompare
