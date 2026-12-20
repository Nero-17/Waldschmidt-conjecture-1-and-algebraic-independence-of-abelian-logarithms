import Q484.HeightFull.GoodOpenChange
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
variable {U V T W : Scheme.{0}} {u : U ⟶ W} {k : T ⟶ U} {b : V ⟶ W} {t : T ⟶ V}
    (h : k ≫ u = t ≫ b)
    {G B : Over U} {X Y : Over W}
    (e : G ≅ (Over.pullback u).obj X)
    (d : B ≅ (Over.pullback u).obj Y)

def goodOpenSquareApp (X : Over W) :
    (Over.pullback k).obj ((Over.pullback u).obj X) ≅
      (Over.pullback t).obj ((Over.pullback b).obj X) :=
  (goodOpenChange u k b t h).app X

theorem goodOpenSquareApp_mon (X : Over W) [GrpObj X] :
    IsMonHom (goodOpenSquareApp h X).hom := by
  let α := ((CategoryTheory.Functor.mapMonCompIso (F := Over.pullback u) (G := Over.pullback k)).inv ≫
    CategoryTheory.Functor.mapMonNatTrans (goodOpenChange u k b t h).hom ≫
    (CategoryTheory.Functor.mapMonCompIso (F := Over.pullback b) (G := Over.pullback t)).hom).app (Mon.mk X)
  have eq : α.hom = (goodOpenSquareApp h X).hom := by
    change 𝟙 _ ≫ (goodOpenSquareApp h X).hom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
  rw [← eq]
  exact inferInstanceAs (IsMonHom α.hom)

def goodOpenSquareIso : (Over.pullback k).obj G ≅
    (Over.pullback t).obj ((Over.pullback b).obj X) :=
  (Over.pullback k).mapIso e ≪≫ goodOpenSquareApp h X

theorem goodOpenSquareIso_mon [GrpObj G] [GrpObj X] [IsMonHom e.hom] :
    IsMonHom (goodOpenSquareIso h e).hom := by
  have := goodOpenSquareApp_mon h X
  exact instIsMonHomComp ((Over.pullback k).map e.hom) (goodOpenSquareApp h X).hom

theorem goodOpenSquareIso_fst :
    (goodOpenSquareIso h e).hom.left ≫ pullback.fst ((Over.pullback b).obj X).hom t ≫
      pullback.fst X.hom b =
    pullback.fst G.hom k ≫ e.hom.left ≫ pullback.fst X.hom u := by
  have hh : ((Over.pullback k).map e.hom).left ≫ pullback.fst ((Over.pullback u).obj X).hom k =
      pullback.fst G.hom k ≫ e.hom.left := pullback.lift_fst _ _ _
  have hf : (goodOpenSquareApp h X).hom.left ≫ pullback.fst ((Over.pullback b).obj X).hom t ≫
      pullback.fst X.hom b = pullback.fst ((Over.pullback u).obj X).hom k ≫
        pullback.fst X.hom u := goodOpenChange_fst u k b t h X
  change ((Over.pullback k).map e.hom ≫ (goodOpenSquareApp h X).hom).left ≫ _ = _
  rw [Over.comp_left, Category.assoc, hf, ← Category.assoc, hh, Category.assoc]

theorem goodOpenSquareIso_natural (p : G ⟶ B) (q : X ⟶ Y)
    (hp : p ≫ d.hom = e.hom ≫ (Over.pullback u).map q) :
    (Over.pullback k).map p ≫ (goodOpenSquareIso h d).hom =
      (goodOpenSquareIso h e).hom ≫ (Over.pullback t).map ((Over.pullback b).map q) := by
  have nat : (Over.pullback k).map ((Over.pullback u).map q) ≫ (goodOpenSquareApp h Y).hom =
      (goodOpenSquareApp h X).hom ≫ (Over.pullback t).map ((Over.pullback b).map q) :=
    (goodOpenChange u k b t h).hom.naturality q
  change _ ≫ (Over.pullback k).map d.hom ≫ (goodOpenSquareApp h Y).hom =
    ((Over.pullback k).map e.hom ≫ (goodOpenSquareApp h X).hom) ≫ _
  rw [← Category.assoc, ← (Over.pullback k).map_comp, hp, (Over.pullback k).map_comp,
    Category.assoc, Category.assoc, nat]

end
end Q484.Height
