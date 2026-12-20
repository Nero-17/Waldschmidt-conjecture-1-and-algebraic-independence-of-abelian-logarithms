import Mathlib

namespace Q484.Height

theorem quasi_extend (Λ quasi : ℤ × ℤ →+ ℂ) (hinj : Function.Injective Λ) :
    ∃ t : ℂ →+ ℂ, ∀ a, t (Λ a) = quasi a := by
  obtain ⟨t, ht⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom Λ hinj quasi
  exact ⟨t, fun a => DFunLike.congr_fun ht a⟩

end Q484.Height
