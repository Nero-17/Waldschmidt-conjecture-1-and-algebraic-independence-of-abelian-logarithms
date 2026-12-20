import Q484.HeightFull.MarkedUnitSection

namespace Q484.Height.MarkedUnit
variable {G B F : Type} [AddCommGroup G] [AddCommGroup B] [Field F]
    (p : G →+ B) (κ : p.ker ≃+ Additive Fˣ)
    (W : B → G) (hW : ∀ x, p (W x) = x)

def translatedSection (a x : B) := W a + W (x-a)

include hW in
theorem translatedSection_proj (a x : B) : p (translatedSection W a x) = x := by
  unfold translatedSection
  rw [map_add,hW,hW,add_sub_cancel]

def sectionFactor (x y : B) : Fˣ :=
  (κ ⟨W x + W y - W (x+y), by
    change p _ = 0
    rw [map_sub,map_add,hW,hW,hW,sub_self]⟩).toMul

theorem translatedChange (a x : B) :
    sectionChange p κ (translatedSection W) (translatedSection_proj p W hW)
      W hW a x = sectionFactor p κ W hW a (x-a) := by
  unfold sectionChange sectionFactor translatedSection
  apply Additive.ofMul.injective
  change κ _ = κ _
  apply congrArg κ
  apply Subtype.ext
  change W a + W (x-a) - W x = W a + W (x-a) - W (a+(x-a))
  rw [add_sub_cancel]

theorem translatedError (a b x y : B) :
    sectionError p κ (translatedSection W) (translatedSection_proj p W hW)
      a b (a+b) x y =
    sectionFactor p κ W hW a b * sectionFactor p κ W hW (x-a) (y-b) := by
  unfold sectionError translatedSection sectionFactor
  apply Additive.ofMul.injective
  change κ _ = κ _ + κ _
  rw [← map_add]
  apply congrArg κ
  apply Subtype.ext
  change W a + W (x-a) + (W b + W (y-b)) - (W (a+b) + W (x+y-(a+b))) =
    W a + W b - W (a+b) + (W (x-a) + W (y-b) - W (x-a+(y-b)))
  rw [show x-a+(y-b) = x+y-(a+b) by abel]
  abel

theorem translatedError_any (a b c x y : B) :
    sectionError p κ (translatedSection W) (translatedSection_proj p W hW)
      a b c x y =
    sectionFactor p κ W hW a b * sectionFactor p κ W hW (x-a) (y-b) *
      (sectionFactor p κ W hW (a+b) (x+y-(a+b)) /
       sectionFactor p κ W hW c (x+y-c)) := by
  rw [← translatedError,← translatedChange,← translatedChange]
  unfold sectionError sectionChange
  apply Additive.ofMul.injective
  change κ _ = κ _ + (κ _ - κ _)
  rw [← map_sub, ← map_add]
  apply congrArg κ
  apply Subtype.ext
  simp only [AddSubgroup.coe_add,AddSubgroup.coe_sub]
  abel

#print axioms translatedError_any
end Q484.Height.MarkedUnit

