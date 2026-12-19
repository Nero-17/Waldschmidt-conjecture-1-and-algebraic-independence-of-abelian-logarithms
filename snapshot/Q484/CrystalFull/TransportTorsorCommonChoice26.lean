import Mathlib
namespace Q484.Crystal
open Filter
theorem transport_torsor_common_lift25
    {P Q R k : Type*} [Infinite P] [Zero k]
    (good₁ good₂ : P → Prop)
    (den₁ den₂ : P → Bool → k)
    (red₁ : Q → P) (red₂ : R → P)
    (h₁ : ∀ᶠ q in cofinite, good₁ q ∧ ∀ b, den₁ q b ≠ 0)
    (h₂ : ∀ᶠ q in cofinite, good₂ q ∧ ∀ b, den₂ q b ≠ 0)
    (lift₁ : ∀ᶠ q in cofinite, ∃ u, red₁ u = q)
    (lift₂ : ∀ᶠ q in cofinite, ∃ v, red₂ v = q) :
    ∃ (q : P) (u : Q) (v : R),
      red₁ u = q ∧ red₂ v = q ∧
      good₁ q ∧ good₂ q ∧
      (∀ b, den₁ q b ≠ 0) ∧ (∀ b, den₂ q b ≠ 0) := by
  obtain ⟨q, ⟨g₁, d₁⟩, ⟨g₂, d₂⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    (h₁.and (h₂.and (lift₁.and lift₂))).exists
  exact ⟨q, u, v, hu, hv, g₁, g₂, d₁, d₂⟩
#print axioms transport_torsor_common_lift25
end Q484.Crystal
