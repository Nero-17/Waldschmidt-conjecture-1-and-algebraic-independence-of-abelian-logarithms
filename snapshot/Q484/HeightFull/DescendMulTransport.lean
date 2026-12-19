import Q484.HeightFull.GoodOpenGroup
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem descendMulTransport {U V W : Scheme.{0}} (X : Over W)
    (u : U ⟶ W) (b : V ⟶ U) (a : V ⟶ W) (h : b ≫ u = a)
    [GrpObj ((Over.pullback a).obj X)]
    (m : (Over.pullback u).obj (X ⊗ X) ⟶ (Over.pullback u).obj X)
    (hm : (Over.pullback b).map m ≫ (goodOpenIso X u b a h).hom =
      (goodOpenIso (X ⊗ X) u b a h).hom ≫
        (Functor.Monoidal.μIso (Over.pullback a) X X).inv ≫ μ[(Over.pullback a).obj X]) :
    let F := Over.pullback u
    let H := Over.pullback b
    let e := goodOpenIso X u b a h
    (Functor.Monoidal.μIso H (F.obj X) (F.obj X)).hom ≫
      H.map ((Functor.Monoidal.μIso F X X).hom ≫ m) ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ μ[(Over.pullback a).obj X] := by
  let F := Over.pullback u
  let H := Over.pullback b
  have hc : ((Functor.Monoidal.μIso H (F.obj X) (F.obj X)).hom ≫
      H.map (Functor.Monoidal.μIso F X X).hom) ≫ (goodOpenIso (X ⊗ X) u b a h).hom =
      ((goodOpenIso X u b a h).hom ⊗ₘ (goodOpenIso X u b a h).hom) ≫
        (Functor.Monoidal.μIso (Over.pullback a) X X).hom := by
    subst a
    simpa only [goodOpenIso, Iso.trans_hom, eqToIso_refl, Iso.refl_hom,
      Category.comp_id, Iso.symm_hom, Iso.app_inv, F, H, Functor.comp_obj,
      Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.comp_μ] using!
      (NatTrans.IsMonoidal.tensor (τ := (Over.pullbackComp b u).inv) X X)
  dsimp only
  rw [Functor.map_comp, Category.assoc (H.map _), hm, ← Category.assoc,
    ← Category.assoc, hc, Category.assoc, Iso.hom_inv_id_assoc]

theorem descendMulCompare {U V W : Scheme.{0}} (X : Over W)
    (u : U ⟶ W) (b : V ⟶ U) (a : V ⟶ W) (h : b ≫ u = a)
    [GrpObj ((Over.pullback a).obj X)]
    (m : (Over.pullback u).obj (X ⊗ X) ⟶ (Over.pullback u).obj X)
    (hm : (Over.pullback b).map m ≫ (goodOpenIso X u b a h).hom =
      (goodOpenIso (X ⊗ X) u b a h).hom ≫
        (Functor.Monoidal.μIso (Over.pullback a) X X).inv ≫ μ[(Over.pullback a).obj X]) :
    let F := Over.pullback u
    let H := Over.pullback b
    let e := goodOpenIso X u b a h
    (e.inv ⊗ₘ e.inv) ≫ Functor.LaxMonoidal.μ H (F.obj X) (F.obj X) ≫
      H.map ((Functor.Monoidal.μIso F X X).hom ≫ m) =
      μ[(Over.pullback a).obj X] ≫ e.inv := by
  intro F H e
  have ht := descendMulTransport X u b a h m hm
  dsimp only [Functor.Monoidal.μIso_hom] at ht ⊢
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, Category.assoc, ht, ← Category.assoc, tensorHom_comp_tensorHom]
  simp [e]

#print axioms descendMulTransport
#print axioms descendMulCompare
end Q484.HeightFull
