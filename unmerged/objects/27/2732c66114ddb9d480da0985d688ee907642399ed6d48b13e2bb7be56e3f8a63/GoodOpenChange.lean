import Q484.HeightFull.GenericModel

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {U V W T : Scheme.{0}}
  (u : U ⟶ W) (k : T ⟶ U) (a : T ⟶ W) (h : k ≫ u = a)

def goodOpenPair : Over.pullback u ⋙ Over.pullback k ≅ Over.pullback a :=
  (Over.pullbackComp k u).symm ≪≫ eqToIso (by cases h; rfl)

theorem goodOpenPair_fst (X : Over W) :
    ((goodOpenPair u k a h).hom.app X).left ≫ pullback.fst X.hom a =
      pullback.fst ((Over.pullback u).obj X).hom k ≫ pullback.fst X.hom u := by
  subst a
  simp [goodOpenPair, Over.pullbackComp]

theorem goodOpenPair_inv_fst (X : Over W) :
    ((goodOpenPair u k a h).inv.app X).left ≫
      pullback.fst ((Over.pullback u).obj X).hom k ≫ pullback.fst X.hom u =
      pullback.fst X.hom a := by
  rw [← goodOpenPair_fst u k a h, ← Category.assoc, ← Over.comp_left]
  simp

variable (b : V ⟶ W) (t : T ⟶ V) (hb : k ≫ u = t ≫ b)

def goodOpenChange : Over.pullback u ⋙ Over.pullback k ≅ Over.pullback b ⋙ Over.pullback t :=
  goodOpenPair u k (t ≫ b) hb ≪≫ (goodOpenPair b t (t ≫ b) rfl).symm

theorem goodOpenChange_fst (X : Over W) :
    ((goodOpenChange u k b t hb).hom.app X).left ≫
      pullback.fst ((Over.pullback b).obj X).hom t ≫ pullback.fst X.hom b =
      pullback.fst ((Over.pullback u).obj X).hom k ≫ pullback.fst X.hom u := by
  change (((goodOpenPair u k (t ≫ b) hb).hom.app X ≫
    (goodOpenPair b t (t ≫ b) rfl).inv.app X)).left ≫ _ = _
  rw [Over.comp_left, Category.assoc, goodOpenPair_inv_fst, goodOpenPair_fst]

theorem goodOpenChange_mon (X : Over W) [GrpObj X] :
    IsMonHom (((goodOpenChange u k b t hb).hom.app X) :
      (Over.pullback k).obj ((Over.pullback u).obj X) ⟶
      (Over.pullback t).obj ((Over.pullback b).obj X)) := by
  let α := (CategoryTheory.Functor.mapMonNatTrans (goodOpenChange u k b t hb).hom).app
    (Mon.mk X)
  exact inferInstanceAs (IsMonHom α.hom)

end
end Q484.Height
