import Q484.HeightFull.MarkedUnitTransition

namespace Q484.Height.MarkedUnit
variable {G B F : Type} [AddCommGroup G] [AddCommGroup B] [Field F]
    (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
    (W : B → G) (hW : ∀ x, p (W x) = x)

theorem translatedRechart (a b c d x y : B) :
    sectionError p κ (translatedSection W) (translatedSection_proj p W hW)
      a b c x y =
    ((sectionFactor p κ W hW d (a-d))⁻¹ * sectionFactor p κ W hW (a-d) (x-a)) *
    ((sectionFactor p κ W hW d (b-d))⁻¹ * sectionFactor p κ W hW (b-d) (y-b)) *
    (sectionFactor p κ W hW d d * sectionFactor p κ W hW (x-d) (y-d)) /
    ((sectionFactor p κ W hW (d+d) (c-(d+d)))⁻¹ *
      sectionFactor p κ W hW (c-(d+d)) (x+y-c)) := by
  rw [← translatedTransition, ← translatedTransition, ← translatedError, ← translatedTransition]
  unfold sectionError sectionChange
  apply Additive.ofMul.injective
  change κ _ = κ _ + κ _ + κ _ - κ _
  rw [← map_add, ← map_add, ← map_sub]
  apply congrArg κ
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub]
  abel

#print axioms translatedRechart
end Q484.Height.MarkedUnit
