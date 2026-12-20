import Q484.HeightFull.DescendStageEqual
import Q484.HeightFull.GoodOpenGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem descendOverMapEqual {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    {X Y : Over (Spec (.of (actionRankRing j)))} [Flat X.hom] [IsSeparated Y.hom]
    {a b : X ⟶ Y}
    (he : (Over.pullback (descendTailBase j)).map a = (Over.pullback (descendTailBase j)).map b) :
    a = b := by
  let k := descendTailBase j
  apply Over.OverMorphism.ext
  refine descendStageEqual j (IsPullback.of_hasPullback X.hom k) Y.hom a.left b.left
    ((Over.w a).trans (Over.w b).symm) ?_
  have hc (d : X ⟶ Y) : ((Over.pullback k).map d).left ≫ pullback.fst Y.hom k =
      pullback.fst X.hom k ≫ d.left := pullback.lift_fst _ _ _
  rw [← hc a,← hc b,he]

theorem descendOverNatural {S T B : Scheme.{0}} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
    (h : k ≫ t = b) {Y Z : Over S} (π : Y ⟶ Z) :
    (Over.pullback k).map ((Over.pullback t).map π) ≫ (goodOpenIso Z t k b h).hom =
      (goodOpenIso Y t k b h).hom ≫ (Over.pullback b).map π := by
  subst b
  simpa [goodOpenIso] using (Over.pullbackComp k t).inv.naturality π

theorem descendOverTriangle {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    {S : Scheme.{0}} {b : Spec (.of K) ⟶ S} {t : Spec (.of (actionRankRing j)) ⟶ S}
    (h : descendTailBase j ≫ t = b) {X Y Z : Over S}
    [Flat ((Over.pullback t).obj X).hom] [IsSeparated ((Over.pullback t).obj Z).hom]
    (π : Y ⟶ Z) (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y)
    (d : (Over.pullback t).obj X ⟶ (Over.pullback t).obj Y)
    (g : (Over.pullback t).obj X ⟶ (Over.pullback t).obj Z)
    (hd : (Over.pullback (descendTailBase j)).map d ≫ (goodOpenIso Y t _ b h).hom =
      (goodOpenIso X t _ b h).hom ≫ a)
    (hg : (Over.pullback (descendTailBase j)).map g ≫ (goodOpenIso Z t _ b h).hom =
      (goodOpenIso X t _ b h).hom ≫ a ≫ (Over.pullback b).map π) :
    d ≫ (Over.pullback t).map π = g := by
  apply descendOverMapEqual j
  rw [← cancel_mono (goodOpenIso Z t _ b h).hom,Functor.map_comp,Category.assoc,
    descendOverNatural h π,← Category.assoc,hd,Category.assoc,hg]

#print axioms descendOverTriangle
end Q484.HeightFull
