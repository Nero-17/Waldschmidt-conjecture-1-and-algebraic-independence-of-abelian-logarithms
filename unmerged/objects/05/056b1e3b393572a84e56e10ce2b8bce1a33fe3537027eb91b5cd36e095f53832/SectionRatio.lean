import Q484.HeightFull.BiextensionDescent
import Q484.Mixed.Divisible

namespace Q484.Height

variable {A H T L : Type} [AddCommGroup A] [AddCommGroup H] [AddCommGroup T]
  [Field L] [IsAlgClosed L]

theorem section_ratio (N : ℕ) (hN : 0 < N) (i : Additive Lˣ →+ H) (π : H →+ A)
    (j : Additive Lˣ →+ T) (θ : H →+ T) (φ : nPullback N π ≃+ T)
    (hex : ∀ x, π x = 0 ↔ ∃ m, i m = x)
    (power : ∀ m, θ (i m) = j (N • m))
    (hφ : ∀ x, φ (pullDiagonal N π x) = θ x)
    (a : killedBy N A) (y : H) (m : Additive Lˣ) (hy : π y = a.val) (hm : N • y = i m) :
    φ (pullbackSection N π a).val = θ y - j m := by
  obtain ⟨d, hd⟩ := Q484.Mixed.unit_pow_onto N hN m.toMul
  have he : N • Additive.ofMul d = m := Additive.toMul.injective hd
  have h : pullDiagonal N π (y - i (Additive.ofMul d)) = (pullbackSection N π a).val := by
    apply Subtype.ext
    apply Prod.ext
    · change π (y - i (Additive.ofMul d)) = a.val
      rw [map_sub, hy, (hex _).mpr ⟨_, rfl⟩, sub_zero]
    · change N • (y - i (Additive.ofMul d)) = 0
      rw [smul_sub, hm, ← map_nsmul, he, sub_self]
  rw [← h, hφ, map_sub, power, he]

theorem biextension_descent_section (N : ℕ) (hN : 0 < N)
    (i : Additive Lˣ →+ H) (π : H →+ A) (j : Additive Lˣ →+ T)
    (p : T →+ A) (θ : H →+ T)
    (surj : Function.Surjective π) (hi : Function.Injective i) (hj : Function.Injective j)
    (hex : ∀ x, π x = 0 ↔ ∃ m, i m = x)
    (tex : ∀ y, p y = 0 ↔ ∃ m, j m = y)
    (base : ∀ x, p (θ x) = π x) (power : ∀ m, θ (i m) = j (N • m)) :
    ∃ φ : nPullback N π ≃+ T, (∀ x, φ (pullDiagonal N π x) = θ x) ∧
      (∀ y, p (φ y) = nPullbackPr N π y) ∧
      ∀ (a : killedBy N A) (y : H) (m : Additive Lˣ), π y = a.val → N • y = i m →
        φ (pullbackSection N π a).val = θ y - j m := by
  have div : Function.Surjective (fun m : Additive Lˣ => N • m) := by
    intro m
    obtain ⟨d, hd⟩ := Q484.Mixed.unit_pow_onto N hN m.toMul
    exact ⟨Additive.ofMul d, Additive.toMul.injective hd⟩
  obtain ⟨φ, hφ, hp⟩ := biextension_descent N i π j p θ surj hi hj hex tex base power div
  exact ⟨φ, hφ, hp, section_ratio N hN i π j θ φ hex power hφ⟩

end Q484.Height
