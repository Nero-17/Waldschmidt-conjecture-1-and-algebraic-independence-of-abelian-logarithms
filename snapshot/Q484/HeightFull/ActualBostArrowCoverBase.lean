import Mathlib

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem actualBostArrowCoverBase {S : Scheme.{0}} {B T : Over S}
    {U : Bool → Over S} (g : ∀ i, U i ⟶ B)
    [∀ i, IsOpenImmersion (g i).left]
    (cover : ∀ x : B.left, ∃ i, x ∈ Set.range (g i).left)
    (f : T ⟶ B) :
    ∃ V : Scheme.OpenCover.{0,0} T.left, ∀ i, ∃ (j : Bool)
        (a : Over.mk (V.f i ≫ T.hom) ⟶ U j),
      a ≫ g j = (Over.homMk (V.f i) rfl : Over.mk (V.f i ≫ T.hom) ⟶ T) ≫ f := by
  let W : Bool → T.left.Opens := fun j => f.left ⁻¹ᵁ (g j).left.opensRange
  have hw : iSup W = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨j,hj⟩ := cover (f.left x)
    exact (le_iSup W j : W j ≤ iSup W) (show x ∈ W j from hj)
  let D := T.left.openCoverOfIsOpenCover W hw
  refine ⟨D, ?_⟩
  intro i
  change Bool at i
  have h : Set.range ((W i).ι ≫ f.left) ⊆ Set.range (g i).left := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  let a := IsOpenImmersion.lift (g i).left ((W i).ι ≫ f.left) h
  have ha : a ≫ (g i).left = (W i).ι ≫ f.left := IsOpenImmersion.lift_fac _ _ _
  have hb : a ≫ (U i).hom = (W i).ι ≫ T.hom := by
    rw [← Over.w (g i), ← Category.assoc, ha, Category.assoc, Over.w]
  refine ⟨i, Over.homMk a hb, ?_⟩
  exact Over.OverMorphism.ext ha

#print axioms actualBostArrowCoverBase
end Q484.HeightFull
