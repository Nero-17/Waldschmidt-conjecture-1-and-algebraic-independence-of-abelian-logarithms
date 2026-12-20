import Mathlib
open scoped NumberField
namespace Q484.Height

variable {A M H T : Type*} [AddCommGroup A] [AddCommGroup M]
    [AddCommGroup H] [AddCommGroup T]

theorem secondPower (N : ℕ) (i : M →+ H) (π : H →+ A) (j : M →+ T)
    (p : T →+ A) (θ : H →+ T)
    (surj : Function.Surjective π) (inj : Function.Injective j)
    (hex : ∀ x, π x = 0 ↔ ∃ m, i m = x)
    (tex : ∀ y, p y = 0 ↔ ∃ m, j m = y)
    (base : ∀ x, p (θ x) = π x) (power : ∀ m, θ (i m) = j (N • m))
    (div : Function.Surjective (fun m : M => N • m)) :
    Function.Surjective θ ∧ ∀ x, θ x = 0 ↔ ∃ m, N • m = 0 ∧ i m = x := by
  constructor
  · intro y
    obtain ⟨x,hx⟩ := surj (p y)
    obtain ⟨m,hm⟩ := (tex (y - θ x)).mp (by rw [map_sub, base, hx, sub_self])
    obtain ⟨a,ha⟩ := div m
    change N • a = m at ha
    exact ⟨i a + x, by rw [map_add, power, ha, hm, sub_add_cancel]⟩
  intro x
  constructor
  · intro hx
    obtain ⟨m,hm⟩ := (hex x).mp (by rw [← base, hx, map_zero])
    exact ⟨m, inj (by rw [← power, hm, hx, map_zero]), hm⟩
  · rintro ⟨m,hm,rfl⟩
    rw [power, hm, map_zero]

variable {H₁ H₂ T₁ T₂ : Type*} [AddCommGroup H₁] [AddCommGroup H₂]
    [AddCommGroup T₁] [AddCommGroup T₂]

theorem equalBase_preimages (π₁ : H₁ →+ A) (π₂ : H₂ →+ A)
    (p₁ : T₁ →+ A) (p₂ : T₂ →+ A) (θ₁ : H₁ →+ T₁) (θ₂ : H₂ →+ T₂)
    (base₁ : ∀ x, p₁ (θ₁ x) = π₁ x) (base₂ : ∀ x, p₂ (θ₂ x) = π₂ x)
    (surj₁ : Function.Surjective θ₁) (surj₂ : Function.Surjective θ₂)
    (y₁ : T₁) (y₂ : T₂) (he : p₁ y₁ = p₂ y₂) :
    ∃ x₁ x₂, π₁ x₁ = π₂ x₂ ∧ θ₁ x₁ = y₁ ∧ θ₂ x₂ = y₂ := by
  obtain ⟨x₁,rfl⟩ := surj₁ y₁
  obtain ⟨x₂,rfl⟩ := surj₂ y₂
  exact ⟨x₁, x₂, by rw [← base₁, ← base₂, he], rfl, rfl⟩

end Q484.Height
