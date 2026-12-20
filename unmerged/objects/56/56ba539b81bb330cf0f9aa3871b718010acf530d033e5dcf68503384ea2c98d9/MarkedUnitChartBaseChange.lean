import Q484.Geometry.Points

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {U B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    (incl : U ⟶ B) (s : U ⟶ T)

theorem markedChartImage (F : Type) [Field F] [Algebra K F]
    (u : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ U)
    (b : schemePoints B (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (y : schemePoints T (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (hb : u ≫ incl = b.toMul) (hy : u ≫ s = y.toMul) :
    (fieldPointArrow K F ≫ u) ≫ incl = (restrictPoints B (fieldPointArrow K F) b).toMul ∧
    (fieldPointArrow K F ≫ u) ≫ s = (restrictPoints T (fieldPointArrow K F) y).toMul := by
  constructor
  · rw [Category.assoc,hb]; rfl
  · rw [Category.assoc,hy]; rfl

theorem markedChartBaseChange [Mono incl]
    (S₀ : schemePoints B (Over.mk (𝟙 (Spec (CommRingCat.of K)))) →
      schemePoints T (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (S : schemePoints B (Over.mk (fieldSpecMap K F)) → schemePoints T (Over.mk (fieldSpecMap K F)))
    (b : schemePoints B (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (h : ∃ u : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ U,
      u ≫ incl = b.toMul ∧ u ≫ s = (S₀ b).toMul)
    (h' : ∃ v : Over.mk (fieldSpecMap K F) ⟶ U,
      v ≫ incl = (restrictPoints B (fieldPointArrow K F) b).toMul ∧
      v ≫ s = (S (restrictPoints B (fieldPointArrow K F) b)).toMul) :
    restrictPoints T (fieldPointArrow K F) (S₀ b) =
      S (restrictPoints B (fieldPointArrow K F) b) := by
  obtain ⟨u,hu,hs⟩ := h
  obtain ⟨v,hv,ht⟩ := h'
  obtain ⟨a,c⟩ := markedChartImage incl s F u b (S₀ b) hu hs
  have e : fieldPointArrow K F ≫ u = v := (cancel_mono incl).mp (a.trans hv.symm)
  apply Additive.toMul.injective
  rw [← c,e,ht]

#print axioms markedChartImage
#print axioms markedChartBaseChange
end Q484.HeightFull
