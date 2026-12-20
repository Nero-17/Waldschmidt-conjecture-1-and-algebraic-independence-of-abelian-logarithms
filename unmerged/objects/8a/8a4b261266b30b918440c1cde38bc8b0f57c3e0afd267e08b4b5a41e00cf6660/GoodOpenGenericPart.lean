import Q484.HeightFull.GoodOpenCoherence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

variable {R K O H J : Type} [CommRing R] [CommRing K] [CommRing O] [CommRing H]
    [Algebra R K] [Algebra R O] [Algebra K H] [Algebra O H]
    (h : ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (algebraMap R O r))
    {G B : Over (Spec (.of K))} {X Y : Over (Spec (.of R))}
    (e : G ≅ (Over.pullback (goodOpenSpec R K)).obj X)
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y)

def goodOpenGenericIso :
    (Over.pullback (goodOpenSpec K H)).obj G ≅
      (Over.pullback (goodOpenSpec O H)).obj ((Over.pullback (goodOpenSpec R O)).obj X) :=
  (Over.pullback (goodOpenSpec K H)).mapIso e ≪≫
    (goodOpenChange _ _ _ _ (goodOpenSpec_comm h)).app X

theorem goodOpenGenericIso_mon [GrpObj G] [GrpObj X] [IsMonHom e.hom] :
    IsMonHom (goodOpenGenericIso h e).hom := by
  have hm := goodOpenChange_mon _ _ _ _ (goodOpenSpec_comm h) X
  change IsMonHom ((Over.pullback (goodOpenSpec K H)).map e.hom ≫
    (goodOpenChange _ _ _ _ (goodOpenSpec_comm h)).hom.app X)
  exact instIsMonHomComp _ _

theorem goodOpenGenericIso_fst :
    (goodOpenGenericIso h e).hom.left ≫
      pullback.fst ((Over.pullback (goodOpenSpec R O)).obj X).hom (goodOpenSpec O H) ≫
      pullback.fst X.hom (goodOpenSpec R O) =
    pullback.fst G.hom (goodOpenSpec K H) ≫ e.hom.left ≫ pullback.fst X.hom (goodOpenSpec R K) := by
  have hh : ((Over.pullback (goodOpenSpec K H)).map e.hom).left ≫
      pullback.fst ((Over.pullback (goodOpenSpec R K)).obj X).hom (goodOpenSpec K H) =
      pullback.fst G.hom (goodOpenSpec K H) ≫ e.hom.left := pullback.lift_fst _ _ _
  change ((Over.pullback (goodOpenSpec K H)).map e.hom ≫
    (goodOpenChange _ _ _ _ (goodOpenSpec_comm h)).hom.app X).left ≫ _ = _
  rw [Over.comp_left, Category.assoc, goodOpenChange_fst, ← Category.assoc, hh, Category.assoc]

end
end Q484.Height
