import Mathlib

namespace Q484.N24

theorem independent_of_opposite_actions
    {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    (φ : G →* A) (ψ : G →* B) (σ : G ≃* G)
    (hf : Function.Surjective φ) (hg : Function.Surjective ψ)
    (ha : ∀ x, φ (σ x) = (φ x)⁻¹) (hb : ∀ x, ψ (σ x) = ψ x)
    (hA : ∀ a : A, ∃ x, x * x = a) (hB : ∀ b : B, ∃ y, y * y = b) :
    Function.Surjective (fun x => (φ x, ψ x)) := by
  rintro ⟨a,b⟩
  obtain ⟨u,rfl⟩ := hA a
  obtain ⟨v,rfl⟩ := hB b
  obtain ⟨x,rfl⟩ := hf u
  obtain ⟨y,rfl⟩ := hg v
  exact ⟨x * (σ x)⁻¹ * (y * σ y), by simp [ha,hb]⟩

end Q484.N24
