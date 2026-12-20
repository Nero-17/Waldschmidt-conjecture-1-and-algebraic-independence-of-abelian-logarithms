import Q484.HeightFull.PicIdealBundle

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]

noncomputable def picIdealOpen : L.left.Opens :=
  ⟨(Set.range zero)ᶜ, (IsClosedImmersion.isClosedEmbedding zero).isClosed_range.isOpen_compl⟩

noncomputable def picIdealTotal : Over (Spec (.of K)) :=
  Over.mk ((picIdealOpen C L zero).ι ≫ L.hom ≫ C.variety.hom)

noncomputable def picIdealProj : picIdealTotal C L zero ⟶ C.variety :=
  Over.homMk ((picIdealOpen C L zero).ι ≫ L.hom) (Category.assoc (picIdealOpen C L zero).ι L.hom C.variety.hom)

noncomputable def picIdealInc : Over.mk (picIdealProj C L zero).left ⟶ L :=
  Over.homMk (picIdealOpen C L zero).ι rfl

instance picIdealIncOpen : IsOpenImmersion (picIdealInc C L zero).left := by
  change IsOpenImmersion (picIdealOpen C L zero).ι
  infer_instance

theorem picIdealComplement :
    Set.range (picIdealInc C L zero).left = (Set.range zero)ᶜ := by
  change Set.range (picIdealOpen C L zero).ι = ↑(picIdealOpen C L zero)
  exact (picIdealOpen C L zero).range_ι

#print axioms picIdealComplement
end Q484.HeightFull

