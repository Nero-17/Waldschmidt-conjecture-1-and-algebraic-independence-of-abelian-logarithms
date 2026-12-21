import Q484.HeightFull.GoodOpenGroup
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem descendUnitTransport {U V W : Scheme.{0}} (X : Over W)
    (u : U ⟶ W) (b : V ⟶ U) (a : V ⟶ W) (h : b ≫ u = a)
    [GrpObj ((Over.pullback a).obj X)]
    (s : (Over.pullback u).obj (𝟙_ (Over W)) ⟶ (Over.pullback u).obj X)
    (hs : (Over.pullback b).map s ≫ (goodOpenIso X u b a h).hom =
      (goodOpenIso (𝟙_ (Over W)) u b a h).hom ≫
        (Functor.Monoidal.εIso (Over.pullback a)).inv ≫ η[(Over.pullback a).obj X]) :
    let F := Over.pullback u
    let H := Over.pullback b
    Functor.LaxMonoidal.ε H ≫ H.map ((Functor.Monoidal.εIso F).hom ≫ s) =
      η[(Over.pullback a).obj X] ≫ (goodOpenIso X u b a h).inv := by
  let F := Over.pullback u
  let H := Over.pullback b
  have hc : (Functor.LaxMonoidal.ε H ≫ H.map (Functor.Monoidal.εIso F).hom) ≫
      (goodOpenIso (𝟙_ (Over W)) u b a h).hom =
        (Functor.Monoidal.εIso (Over.pullback a)).hom := by
    subst a
    simpa only [goodOpenIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
      Category.comp_id, Iso.symm_hom, Iso.app_inv, F, H, Functor.comp_obj,
      Functor.Monoidal.εIso_hom, Functor.LaxMonoidal.comp_ε] using!
      (NatTrans.IsMonoidal.unit (τ := (Over.pullbackComp b u).inv))
  dsimp only
  apply (cancel_mono (goodOpenIso X u b a h).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.map_comp, Category.assoc (H.map _), hs, ← Category.assoc,
    ← Category.assoc, hc, Iso.hom_inv_id_assoc]

#print axioms descendUnitTransport
end Q484.HeightFull
