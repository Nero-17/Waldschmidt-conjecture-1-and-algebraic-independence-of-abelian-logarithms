import Q484.HeightFull.ActualBostCotangentCompose
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}
  {D : Type*} [Category D] {X Y : D}

noncomputable def actualBostCotangentFactor
    (p : ActualBostPushTest E F b) (r : ActualBostPushRealize p X Y)
    (noAut : ∀ i : Y ≅ Y, i = Iso.refl _)
    (rigid : ∀ u z : ActualArrowOver E F L, actualBostAll u b → actualBostAll z b → u = z)
    {C : Type*} (cls : D → C)
    (bost : cls X = cls Y → Nonempty (X ≅ Y))
    (compatible : ∀ u : ActualArrowOver E F L, actualBostAll u b → cls X = cls Y) :
    {u : ActualArrowOver E F L // actualBostAll u b} ≃ (X ≅ Y) := by
  refine (Equiv.ofBijective (actualBostCotangentCompose p r) ⟨?_,?_⟩).symm
  · intro i j _
    have e := congrArg Iso.hom (noAut (i.symm ≪≫ j))
    change i.inv ≫ j.hom = 𝟙 _ at e
    apply Iso.ext
    simpa using congrArg (fun f => i.hom ≫ f) e.symm
  · rintro ⟨u,hu⟩
    obtain ⟨i⟩ := bost (compatible u hu)
    exact ⟨i,Subtype.ext (rigid _ u (actualBostCotangentCompose p r i).property hu)⟩

#print axioms actualBostCotangentFactor
end Q484.HeightFull
