import Q484.HeightFull.PullDiagonal
import Q484.Height.SectionPull
open scoped NumberField
namespace Q484.Height

variable {A T H₁ H₂ Γ : Type} [AddCommGroup A] [AddCommGroup T]
  [AddCommGroup H₁] [AddCommGroup H₂] [Group Γ]
  [DistribMulAction Γ A] [DistribMulAction Γ T]

theorem equivariantDescent (N : ℕ) (π₁ : H₁ →+ A) (π₂ : H₂ →+ A)
    (θ₁ : H₁ →+ T) (θ₂ : H₂ →+ T)
    (φ₁ : nPullback N π₁ ≃+ T) (φ₂ : nPullback N π₂ ≃+ T)
    (g : Γ) (lift : H₁ →+ H₂) (comm : ∀ h, g • π₁ h = π₂ (lift h))
    (act : ∀ h, θ₂ (lift h) = g • θ₁ h)
    (diag₁ : ∀ h, φ₁ (pullDiagonal N π₁ h) = θ₁ h)
    (diag₂ : ∀ h, φ₂ (pullDiagonal N π₂ h) = θ₂ h)
    (surj : Function.Surjective (pullDiagonal N π₁)) (x : nPullback N π₁) :
    g • φ₁ x = φ₂ (nPullbackMap N π₁ π₂ (pullBaseMap g) lift comm x) := by
  obtain ⟨h,rfl⟩ := surj x
  have he : nPullbackMap N π₁ π₂ (pullBaseMap g) lift comm (pullDiagonal N π₁ h) =
      pullDiagonal N π₂ (lift h) :=
    Subtype.ext (Prod.ext (comm h) (map_nsmul lift N h))
  rw [he, diag₁, diag₂, act]

end Q484.Height
