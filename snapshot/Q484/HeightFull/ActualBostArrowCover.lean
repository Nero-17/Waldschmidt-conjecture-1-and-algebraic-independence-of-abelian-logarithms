import Q484.HeightFull.ActualBostArrowCoverBase
import Q484.HeightFull.ActualBostArrowCoverPoint

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} (b : Fin F.degree → L)
  {U : Bool → Over (Spec (.of K))} (σ : ∀ j, U j ⟶ Over.mk (fieldSpecMap K L))
  (r : ∀ j, U j ⟶ E.total) (t : ∀ j, U j ⟶ F.total)

theorem actualBostArrowCover (hd : E.degree = 1)
    (g : ∀ j, U j ⟶ actualArrowTest L A.variety) [∀ j, IsOpenImmersion (g j).left]
    (cover : ∀ z : (actualArrowTest L A.variety).left, ∃ j, z ∈ Set.range (g j).left)
    (hg : ∀ j, g j ≫ actualArrowFirst L A.variety = r j ≫ E.projection)
    (hs : ∀ j, g j ≫ actualArrowSecond L A.variety = σ j)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
    ∃ V : Scheme.OpenCover.{0,0} T.left, ∀ i, ∃ y, actualBostLocal b σ r t
      ((Over.homMk (V.f i) rfl : Over.mk (V.f i ≫ T.hom) ⟶ T) ≫ s)
      ((Over.homMk (V.f i) rfl : Over.mk (V.f i ≫ T.hom) ⟶ T) ≫ x) y := by
  let q := x ≫ E.projection
  have w : q.left ≫ A.variety.hom = s.left ≫ fieldSpecMap K L :=
    (Over.w q).trans (Over.w s).symm
  let f : T ⟶ actualArrowTest L A.variety :=
    Over.homMk (pullback.lift q.left s.left w) (by
      change _ ≫ pullback.fst A.variety.hom (fieldSpecMap K L) ≫ A.variety.hom = _
      rw [pullback.lift_fst_assoc, Over.w])
  have hf : f ≫ actualArrowFirst L A.variety = q :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hf' : f ≫ actualArrowSecond L A.variety = s :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  obtain ⟨V,hV⟩ := actualBostArrowCoverBase g cover f
  refine ⟨V,fun i => ?_⟩
  obtain ⟨j,a,ha⟩ := hV i
  refine actualBostArrowCoverPoint b σ r t hd _ _ j a ?_ ?_
  · rw [← hs, ← Category.assoc, ha, Category.assoc, hf']
  · rw [Category.assoc, ← hg, ← Category.assoc, ha, Category.assoc, hf, Category.assoc]

#print axioms actualBostArrowCover
end Q484.HeightFull
