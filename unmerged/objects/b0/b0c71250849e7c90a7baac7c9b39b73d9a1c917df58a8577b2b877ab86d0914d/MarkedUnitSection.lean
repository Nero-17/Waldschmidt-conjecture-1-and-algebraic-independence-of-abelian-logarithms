import Q484.HeightFull.MarkedUnitAtlas

namespace Q484.Height.MarkedUnit
open MvPolynomial Real
variable {G B J F : Type} [AddCommGroup G] [AddCommGroup B] [Field F]
  (π : G →+ B) (κ : π.ker ≃+ Additive Lˣ)
  (S : J → B → G) (hS : ∀ j x, π (S j x) = x)
  (W : B → G) (hW : ∀ x, π (W x) = x)

def sectionUnit (j : J) (y : G) : Lˣ :=
  (κ ⟨y - S j (π y), by change π _ = 0; rw [map_sub,hS,sub_self]⟩).toMul

def sectionError (i j k : J) (x y : B) : Lˣ :=
  (κ ⟨S i x + S j y - S k (x+y), by
    change π _ = 0
    rw [map_sub,map_add,hS,hS,hS,sub_self]⟩).toMul

def sectionChange (j : J) (x : B) : Lˣ :=
  (κ ⟨S j x - W x, by change π _ = 0; rw [map_sub,hS,hW,sub_self]⟩).toMul

def markedCoordinate (y : G) : Lˣ :=
  (κ ⟨y - W (π y), by change π _ = 0; rw [map_sub,hW,sub_self]⟩).toMul

theorem sectionLaw (i j k : J) (y w : G) :
    sectionUnit π κ S hS k (y+w) =
    sectionUnit π κ S hS i y * sectionUnit π κ S hS j w *
      sectionError π κ S hS i j k (π y) (π w) := by
  unfold sectionUnit sectionError
  apply Additive.ofMul.injective
  change κ _ = κ _ + κ _ + κ _
  rw [← map_add, ← map_add]
  apply congrArg κ
  apply Subtype.ext
  change y+w - S k (π (y+w)) =
    (y - S i (π y)) + (w - S j (π w)) + (S i (π y) + S j (π w) - S k (π y + π w))
  rw [map_add]
  abel

theorem sectionSwitch (j : J) (y : G) :
    markedCoordinate π κ W hW y =
      sectionUnit π κ S hS j y * sectionChange π κ S hS W hW j (π y) := by
  unfold markedCoordinate sectionUnit sectionChange
  apply Additive.ofMul.injective
  change κ _ = κ _ + κ _
  rw [← map_add]
  apply congrArg κ
  apply Subtype.ext
  change y - W (π y) = (y - S j (π y)) + (S j (π y) - W (π y))
  abel

#print axioms sectionLaw
#print axioms sectionSwitch
end Q484.Height.MarkedUnit

