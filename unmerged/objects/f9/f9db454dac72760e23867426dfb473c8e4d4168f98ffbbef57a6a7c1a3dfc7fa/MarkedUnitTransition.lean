import Q484.HeightFull.MarkedUnitTranslate

namespace Q484.Height.MarkedUnit
variable {G B F : Type} [AddCommGroup G] [AddCommGroup B] [Field F]
    (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
    (W : B → G) (hW : ∀ x, p (W x) = x)

theorem translatedTransition (a b x : B) :
    sectionChange p κ (translatedSection W) (translatedSection_proj p W hW)
      (translatedSection W b) (translatedSection_proj p W hW b) a x =
    (sectionFactor p κ W hW b (a-b))⁻¹ * sectionFactor p κ W hW (a-b) (x-a) := by
  unfold sectionChange translatedSection sectionFactor
  apply Additive.ofMul.injective
  change κ _ = -κ _ + κ _
  rw [← map_neg, ← map_add]
  apply congrArg κ
  apply Subtype.ext
  change W a + W (x-a) - (W b + W (x-b)) =
    -(W b + W (a-b) - W (b+(a-b))) + (W (a-b) + W (x-a) - W (a-b+(x-a)))
  rw [add_sub_cancel, show a-b+(x-a) = x-b by abel]
  abel

#print axioms translatedTransition
end Q484.Height.MarkedUnit
