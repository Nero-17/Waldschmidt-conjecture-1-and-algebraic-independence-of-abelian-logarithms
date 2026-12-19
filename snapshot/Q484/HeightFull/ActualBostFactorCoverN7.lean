import Q484.HeightFull.ActualBostFactorRelN7
import Q484.JointCrystal.CurveLocalSectionPull

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]
  {U : VectorExtension (actualBostGeomBaseN7 A L)} {E F : VectorExtension A}

theorem actualBostFactorCoverN7 (p : ActualBostTestArrowN7 U E)
    (q : ActualBostTestArrowN7 U F) (a : Fin F.degree → L) (hd : E.degree = 1)
    (sections : ∀ z : (actualBostGeomBaseN7 A L).variety.left,
      ∃ V : (actualBostGeomBaseN7 A L).variety.left.Opens, z ∈ V ∧
        ∃ t : openSource (actualBostGeomBaseN7 A L).variety V ⟶ U.total,
          t ≫ U.projection = openArrow (actualBostGeomBaseN7 A L).variety V)
    (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (x : T ⟶ E.total) :
    ∃ V : T.left.OpenCover.{0}, ∀ i : V.I₀, ∃ y,
      actualBostFactorRelN7 p q a hd (actualBostInc V i ≫ s) (actualBostInc V i ≫ x) y := by
  let r := x ≫ E.projection
  have hr : r.left ≫ A.variety.hom = s.left ≫ fieldSpecMap K L :=
    (Over.w r).trans (Over.w s).symm
  let f : actualBostTestN7 s ⟶ (actualBostGeomBaseN7 A L).variety :=
    Over.homMk (pullback.lift r.left s.left hr) (pullback.lift_snd _ _ _)
  choose W hw t ht using Q484.JointCrystal.curve_local_section_pullback U.projection sections f
  have hW : iSup W = ⊤ := by
    apply top_unique
    intro z _
    exact (le_iSup W z : W z ≤ iSup W) (hw z)
  let V := T.left.openCoverOfIsOpenCover W hW
  refine ⟨V,fun i => ?_⟩
  change T.left at i
  let j := actualBostInc (T:=T) V i
  let u : actualBostTestN7 (j ≫ s) ⟶ U.total := t i
  have hu : u ≫ U.projection = actualBostRestrictN7 j s ≫ f := ht i
  have he : p.app (j ≫ s) u ≫ E.projection = (j ≫ x) ≫ E.projection := by
    rw [p.proj,hu,Category.assoc]
    apply Over.OverMorphism.ext
    change (j.left ≫ pullback.lift r.left s.left hr) ≫
      pullback.fst A.variety.hom (fieldSpecMap K L) = j.left ≫ r.left
    rw [Category.assoc,pullback.lift_fst]
  have hz : E.project _ (Additive.ofMul (j ≫ x) - Additive.ofMul (p.app (j ≫ s) u)) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg Additive.ofMul he.symm
  obtain ⟨w,hw'⟩ := (E.exactness _ _).mp hz
  have h := sub_eq_iff_eq_add.mp hw'.symm
  rw [add_comm] at h
  refine ⟨_,u,w,h,rfl⟩

#print axioms actualBostFactorCoverN7
end Q484.HeightFull
