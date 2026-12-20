import Q484.HeightFull.DescendOverTriangle
import Q484.HeightFull.DescendOverTail
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

theorem descendIsoAt {K : Type} [Field K] [NumberField K] (j : actionRankIndex K)
    {S : Scheme.{0}} {b : Spec (.of K) ⟶ S} {t : Spec (.of (actionRankRing j)) ⟶ S}
    (h : descendTailBase j ≫ t = b) {X Y : Over S}
    [Flat X.hom] [IsSeparated X.hom] [Flat Y.hom] [IsSeparated Y.hom]
    (f : X ⟶ Y) [IsIso ((Over.pullback b).map f)]
    (d : (Over.pullback t).obj Y ⟶ (Over.pullback t).obj X)
    (hd : (Over.pullback (descendTailBase j)).map d ≫ (goodOpenIso X t _ b h).hom =
      (goodOpenIso Y t _ b h).hom ≫ inv ((Over.pullback b).map f)) :
    IsIso ((Over.pullback t).map f) := by
  have hx : Flat ((Over.pullback t).obj X).hom := by
    change Flat (pullback.snd X.hom t)
    infer_instance
  have hy : Flat ((Over.pullback t).obj Y).hom := by
    change Flat (pullback.snd Y.hom t)
    infer_instance
  have sx : IsSeparated ((Over.pullback t).obj X).hom := by
    change IsSeparated (pullback.snd X.hom t)
    infer_instance
  have sy : IsSeparated ((Over.pullback t).obj Y).hom := by
    change IsSeparated (pullback.snd Y.hom t)
    infer_instance
  refine ⟨⟨d,?_,?_⟩⟩
  · apply descendOverMapEqual j
    rw [Functor.map_comp,CategoryTheory.Functor.map_id,← cancel_mono (goodOpenIso X t _ b h).hom,
      Category.assoc,hd,← Category.assoc,descendOverNatural h f,Category.assoc,
      IsIso.hom_inv_id,Category.comp_id,Category.id_comp]
  · apply descendOverMapEqual j
    rw [Functor.map_comp,CategoryTheory.Functor.map_id,← cancel_mono (goodOpenIso Y t _ b h).hom,
      Category.assoc,descendOverNatural h f,← Category.assoc,hd,Category.assoc,
      IsIso.inv_hom_id,Category.comp_id,Category.id_comp]

#print axioms descendIsoAt
end Q484.HeightFull

