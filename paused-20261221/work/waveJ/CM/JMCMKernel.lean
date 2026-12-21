import JKSection

namespace Q484.JointCrystal

theorem cm_rigidification_zero {G B I F : Type*} [AddCommGroup G] [AddCommGroup B]
    [Field F] (π : G →+ B) (coord : π.ker ≃+ (I → Additive Fˣ))
    (x : G) (hx : π x = 0)
    (h : ∀ i, (coord ⟨x, hx⟩ i).toMul = 1) : x = 0 := by
  have he : (⟨x, hx⟩ : π.ker) = 0 := by
    apply coord.injective
    rw [map_zero]
    funext i
    exact congrArg Additive.ofMul (h i)
  exact congrArg Subtype.val he

end Q484.JointCrystal
