import Q484.HeightFull.GoodOpenSquareCompare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus
set_option maxHeartbeats 140000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

theorem goodOpenExactCompare {K H O R I J : Type} [CommRing K] [CommRing R]
    [CommRing O] [CommRing H] [Algebra R K] [Algebra K H] [Algebra R O] [Algebra O H]
    (h : ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (algebraMap R O r))
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [GrpObj Y]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) (incl : schemeTorus R J ⟶ X)
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B))
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hp : ∀ j, a j ≫ d₀.hom = e₀.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ pr j))
    (hc : c ≫ e₀.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl) :
      let F := Over.pullback (goodOpenSpec R O)
      ∃ (e : (Over.pullback (goodOpenSpec K H)).obj G ≅ (Over.pullback (goodOpenSpec O H)).obj (F.obj X))
        (d : (Over.pullback (goodOpenSpec K H)).obj B ≅ (Over.pullback (goodOpenSpec O H)).obj (F.obj Y)),
        IsMonHom e.hom ∧ IsMonHom d.hom ∧
        e.hom.left ≫ pullback.fst (F.obj X).hom (goodOpenSpec O H) ≫ pullback.fst X.hom (goodOpenSpec R O) =
          pullback.fst G.hom (goodOpenSpec K H) ≫ e₀.hom.left ≫ pullback.fst X.hom (goodOpenSpec R K) ∧
        (∀ j, (Over.pullback (goodOpenSpec K H)).map (a j) ≫ d.hom =
          e.hom ≫ (Over.pullback (goodOpenSpec O H)).map (F.map π ≫ F.map (pr j))) ∧
        torusLift K H J ≫ (Over.pullback (goodOpenSpec K H)).map c ≫ e.hom =
          torusLift O H J ≫ (Over.pullback (goodOpenSpec O H)).map (torusLift R O J ≫ F.map incl) := by
  exact goodOpenSquare_compare (U := Spec (.of K)) (V := Spec (.of O))
    (T := Spec (.of H)) (W := Spec (.of R)) (u := goodOpenSpec R K) (k := goodOpenSpec K H)
    (b := goodOpenSpec R O) (t := goodOpenSpec O H) (Dk := schemeTorus K J)
    (Do := schemeTorus O J) (Dh := schemeTorus H J) (A := schemeTorus R J)
    (G := G) (B := B) (X := X) (Y := Y) (Z := Z) (I := I)
    (goodOpenSpec_comm (R := R) (K := K) (O := O) (H := H) h)
    π pr a e₀ d₀ c incl (torusLift R K J) (torusLift R O J)
    (torusLift K H J) (torusLift O H J) hp hc
    (goodOpenTorus_comm (R := R) (K := K) (O := O) (H := H) h J)

end Q484.Height


