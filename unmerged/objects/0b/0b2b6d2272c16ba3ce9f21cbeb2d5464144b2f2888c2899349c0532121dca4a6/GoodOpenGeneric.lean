import Q484.HeightFull.GoodOpenCoherence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
noncomputable section
set_option maxHeartbeats 900000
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
    (goodOpenChange (goodOpenSpec R K) (goodOpenSpec K H) (goodOpenSpec R O) (goodOpenSpec O H) (goodOpenSpec_comm (R := R) (K := K) (H := H) (O := O) h)).app X

theorem goodOpenGenericIso_mon [GrpObj G] [GrpObj X] [IsMonHom e.hom] :
    IsMonHom (goodOpenGenericIso (R := R) (K := K) (H := H) (O := O) h e).hom := by
  have hm := goodOpenChange_mon (goodOpenSpec R K) (goodOpenSpec K H) (goodOpenSpec R O) (goodOpenSpec O H) (goodOpenSpec_comm (R := R) (K := K) (H := H) (O := O) h) X
  change IsMonHom ((Over.pullback (goodOpenSpec K H)).map e.hom ≫
    (goodOpenChange (goodOpenSpec R K) (goodOpenSpec K H) (goodOpenSpec R O) (goodOpenSpec O H) (goodOpenSpec_comm (R := R) (K := K) (H := H) (O := O) h)).hom.app X)
  exact instIsMonHomComp _ _

theorem goodOpenGenericIso_fst :
    (goodOpenGenericIso (R := R) (K := K) (H := H) (O := O) h e).hom.left ≫
      pullback.fst ((Over.pullback (goodOpenSpec R O)).obj X).hom (goodOpenSpec O H) ≫
      pullback.fst X.hom (goodOpenSpec R O) =
    pullback.fst G.hom (goodOpenSpec K H) ≫ e.hom.left ≫ pullback.fst X.hom (goodOpenSpec R K) := by
  have hh : ((Over.pullback (goodOpenSpec K H)).map e.hom).left ≫
      pullback.fst ((Over.pullback (goodOpenSpec R K)).obj X).hom (goodOpenSpec K H) =
      pullback.fst G.hom (goodOpenSpec K H) ≫ e.hom.left := pullback.lift_fst _ _ _
  change ((Over.pullback (goodOpenSpec K H)).map e.hom ≫
    (goodOpenChange (goodOpenSpec R K) (goodOpenSpec K H) (goodOpenSpec R O) (goodOpenSpec O H) (goodOpenSpec_comm (R := R) (K := K) (H := H) (O := O) h)).hom.app X).left ≫ _ = _
  rw [Over.comp_left, Category.assoc, goodOpenChange_fst, ← Category.assoc, hh, Category.assoc]

theorem goodOpenGenericIso_natural (p : G ⟶ B) (q : X ⟶ Y)
    (hp : p ≫ d.hom = e.hom ≫ (Over.pullback (goodOpenSpec R K)).map q) :
    (Over.pullback (goodOpenSpec K H)).map p ≫ (goodOpenGenericIso (R := R) (K := K) (H := H) (O := O) h d).hom =
      (goodOpenGenericIso (R := R) (K := K) (H := H) (O := O) h e).hom ≫ (Over.pullback (goodOpenSpec O H)).map
        ((Over.pullback (goodOpenSpec R O)).map q) := by
  let α := (goodOpenChange (goodOpenSpec R K) (goodOpenSpec K H) (goodOpenSpec R O) (goodOpenSpec O H) (goodOpenSpec_comm (R := R) (K := K) (H := H) (O := O) h)).hom
  let F := Over.pullback (goodOpenSpec K H)
  change F.map p ≫ F.map d.hom ≫ α.app Y =
    (F.map e.hom ≫ α.app X) ≫ (Over.pullback (goodOpenSpec R O) ⋙
      Over.pullback (goodOpenSpec O H)).map q
  have nat : F.map ((Over.pullback (goodOpenSpec R K)).map q) ≫ α.app Y =
      α.app X ≫ (Over.pullback (goodOpenSpec R O) ⋙ Over.pullback (goodOpenSpec O H)).map q :=
    α.naturality q
  rw [← Category.assoc, ← F.map_comp, hp, F.map_comp, Category.assoc, Category.assoc, nat]

theorem goodOpenGenericIso_torus (c : schemeTorus K J ⟶ G) (i : schemeTorus R J ⟶ X)
    (hc : c ≫ e.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map i) :
    torusLift K H J ≫ (Over.pullback (goodOpenSpec K H)).map c ≫ (goodOpenGenericIso (R := R) (K := K) (H := H) (O := O) h e).hom =
      torusLift O H J ≫ (Over.pullback (goodOpenSpec O H)).map
        (torusLift R O J ≫ (Over.pullback (goodOpenSpec R O)).map i) := by
  let α := (goodOpenChange (goodOpenSpec R K) (goodOpenSpec K H) (goodOpenSpec R O) (goodOpenSpec O H) (goodOpenSpec_comm (R := R) (K := K) (H := H) (O := O) h)).hom
  let F := Over.pullback (goodOpenSpec K H)
  let L := Over.pullback (goodOpenSpec R K) ⋙ F
  let M := Over.pullback (goodOpenSpec R O) ⋙ Over.pullback (goodOpenSpec O H)
  change torusLift K H J ≫ F.map c ≫ F.map e.hom ≫ α.app X = _
  rw [← Category.assoc (F.map c), ← F.map_comp, hc, F.map_comp,
    Category.assoc (F.map (torusLift R K J)), CategoryTheory.Functor.map_comp]
  change torusLift K H J ≫ F.map (torusLift R K J) ≫ L.map i ≫ α.app X =
    torusLift O H J ≫ (Over.pullback (goodOpenSpec O H)).map (torusLift R O J) ≫ M.map i
  have hw : L.map i ≫ α.app X = α.app _ ≫ M.map i := α.naturality i
  rw [hw, ← Category.assoc (F.map (torusLift R K J)), ← Category.assoc, goodOpenTorus_comm h,
    Category.assoc]

end
end Q484.Height

