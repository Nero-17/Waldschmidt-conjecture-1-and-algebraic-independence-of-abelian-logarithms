import Q484.HeightFull.PicGeoGlueTriple

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (D : Scheme.GlueData.{0}) {S : Scheme.{0}}
  (U : D.J → S.Opens) (p : ∀ i, D.U i ⟶ (U i).toScheme)
  (compat : ∀ i j, D.f i j ≫ p i ≫ (U i).ι =
    (D.t i j ≫ D.f j i) ≫ p j ≫ (U j).ι)

include compat in
def picTotalProjection : D.glued ⟶ S := by
  fapply Multicoequalizer.desc
  · exact fun i => p i ≫ (U i).ι
  rintro ⟨i,j⟩
  exact compat i j

@[reassoc] theorem picTotalProjection_chart (i : D.J) :
    D.ι i ≫ picTotalProjection D U p compat = p i ≫ (U i).ι :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- If each overlap is the inverse image of the corresponding base open,
then every original patch is the full restriction of the glued space. -/
theorem picTotalChart
    (overlap : ∀ (i j : D.J) (x : D.U i),
      (p i ≫ (U i).ι) x ∈ Set.range (U j).ι → x ∈ Set.range (D.f i j))
    (i : D.J) :
    IsPullback (p i) (D.ι i) (U i).ι (picTotalProjection D U p compat) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (picTotalProjection_chart D U p compat i)
  ext x
  change picTotalProjection D U p compat x ∈ Set.range (U i).ι ↔ x ∈ Set.range (D.ι i)
  constructor
  · obtain ⟨j,y,rfl⟩ := D.openCover.exists_eq x
    change picTotalProjection D U p compat (D.ι j y) ∈ Set.range (U i).ι →
      D.ι j y ∈ Set.range (D.ι i)
    rw [← Scheme.Hom.comp_apply, picTotalProjection_chart]
    intro h
    obtain ⟨z,rfl⟩ := overlap j i y h
    refine ⟨(D.t j i ≫ D.f i j) z, ?_⟩
    change ((D.t j i ≫ D.f i j) ≫ D.ι i) z = (D.f j i ≫ D.ι j) z
    rw [Category.assoc, D.glue_condition]
  · rintro ⟨y,rfl⟩
    refine ⟨p i y, ?_⟩
    change (p i ≫ (U i).ι) y = (D.ι i ≫ picTotalProjection D U p compat) y
    rw [picTotalProjection_chart]

#print axioms picTotalChart
end
end Q484.HeightFull
