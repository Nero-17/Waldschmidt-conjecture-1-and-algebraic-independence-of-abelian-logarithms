import Mathlib
namespace Q484.JointCrystal
theorem cm_chart_specialization {R S F : Type*}
    [CommRing R] [CommRing S] [Field F]
    (arch : R →+* S) (hinj : Function.Injective arch)
    (ev : R → F) (u v : Fˣ) (N₁ D₁ N₂ D₂ : R)
    (h : arch N₁ * arch D₂ = arch N₂ * arch D₁)
    (left : ev (N₁ * D₂) = ev N₁ * ev D₂)
    (right : ev (N₂ * D₁) = ev N₂ * ev D₁)
    (hu : ev D₁ * (u : F) = ev N₁) (hv : ev D₂ * (v : F) = ev N₂)
    (h₁ : ev N₁ ≠ 0) (h₂ : ev N₂ ≠ 0) : u = v := by
  have hR : N₁ * D₂ = N₂ * D₁ := hinj (by simpa only [map_mul] using h)
  have d₁ : ev D₁ ≠ 0 := fun e => h₁ (by rw [← hu, e, zero_mul])
  have d₂ : ev D₂ ≠ 0 := fun e => h₂ (by rw [← hv, e, zero_mul])
  apply Units.ext
  apply mul_left_cancel₀ (mul_ne_zero d₁ d₂)
  calc
    ev D₁ * ev D₂ * (u : F) = ev N₁ * ev D₂ := by rw [← hu]; ring
    _ = ev N₂ * ev D₁ := left.symm.trans ((congrArg ev hR).trans right)
    _ = ev D₁ * ev D₂ * (v : F) := by rw [← hv]; ring
end Q484.JointCrystal
