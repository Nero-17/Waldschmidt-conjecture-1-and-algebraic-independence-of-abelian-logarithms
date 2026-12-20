import Q484.HeightFull.PullDiagonal
import Q484.Height.BaerDifference

namespace Q484.Height
variable {A M T H₁ H₂ H₃ : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup T]
  [AddCommGroup H₁] [AddCommGroup H₂] [AddCommGroup H₃]

theorem baer_descent (N : ℕ) (π₁ : H₁ →+ A) (π₂ : H₂ →+ A) (π₃ : H₃ →+ A)
    (F : baerFibre π₁ π₂ →+ H₃) (base : ∀ z, π₃ (F z) = π₁ z.val.1)
    (i : M →+ T) (θ₁ : H₁ →+ T) (θ₂ : H₂ →+ (A × M)) (θ₃ : H₃ →+ T)
    (compat : ∀ z, θ₃ (F z) = θ₁ z.val.1 + i (θ₂ z.val.2).2)
    (φ₁ : nPullback N π₁ ≃+ T) (φ₂ : nPullback N π₂ ≃+ (A × M))
    (φ₃ : nPullback N π₃ ≃+ T)
    (h₁ : ∀ x, φ₁ (pullDiagonal N π₁ x) = θ₁ x)
    (h₂ : ∀ x, φ₂ (pullDiagonal N π₂ x) = θ₂ x)
    (h₃ : ∀ x, φ₃ (pullDiagonal N π₃ x) = θ₃ x)
    (surj₁ : Function.Surjective (pullDiagonal N π₁))
    (surj₂ : Function.Surjective (pullDiagonal N π₂))
    (a : A) (z : baerFibre π₁ π₂) (ha : N • a = π₁ z.val.1) :
    φ₃ (baerPoint N π₃ a (F z) (ha.trans (base z).symm)) =
      φ₁ (baerPoint N π₁ a z.val.1 ha) +
        i (φ₂ (baerPoint N π₂ a z.val.2 (ha.trans z.property))).2 := by
  obtain ⟨x, hx⟩ := surj₁ (baerPoint N π₁ a z.val.1 ha)
  obtain ⟨y, hy⟩ := surj₂ (baerPoint N π₂ a z.val.2 (ha.trans z.property))
  have hxa : π₁ x = a := congrArg (fun w : nPullback N π₁ => w.val.1) hx
  have hya : π₂ y = a := congrArg (fun w : nPullback N π₂ => w.val.1) hy
  let w : baerFibre π₁ π₂ := ⟨(x, y), hxa.trans hya.symm⟩
  have hw : N • w = z := Subtype.ext (Prod.ext
    (congrArg (fun b : nPullback N π₁ => b.val.2) hx)
    (congrArg (fun b : nPullback N π₂ => b.val.2) hy))
  have hf : pullDiagonal N π₃ (F w) = baerPoint N π₃ a (F z) (ha.trans (base z).symm) :=
    Subtype.ext (Prod.ext ((base w).trans hxa)
      ((map_nsmul F N w).symm.trans (congrArg F hw)))
  rw [← hf, ← hx, ← hy, h₃, h₁, h₂]
  exact compat w

end Q484.Height
