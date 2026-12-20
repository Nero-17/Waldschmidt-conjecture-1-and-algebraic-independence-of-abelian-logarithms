import Q484.HeightFull.GoodOpenSquareCompare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus
set_option maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000

theorem goodOpenRawTorus {R K O H : Type} [CommRing R] [CommRing K] [CommRing O] [CommRing H]
    [Algebra R K] [Algebra R O] [Algebra K H] [Algebra O H]
    (h : ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (algebraMap R O r)) (J : Type) :
    torusLift K H J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K H)))).map (torusLift R K J) ≫
      (goodOpenChange (Spec.map (CommRingCat.ofHom (algebraMap R K))) (Spec.map (CommRingCat.ofHom (algebraMap K H)))
        (Spec.map (CommRingCat.ofHom (algebraMap R O))) (Spec.map (CommRingCat.ofHom (algebraMap O H)))
        (goodOpenSpec_comm h)).hom.app (schemeTorus R J) =
    torusLift O H J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).map (torusLift R O J) :=
  goodOpenTorus_comm h J

theorem goodOpenRawCompare {K H O R I J : Type} [CommRing K] [CommRing R]
    [CommRing O] [CommRing H] [Algebra R K] [Algebra K H] [Algebra R O] [Algebra O H]
    (h : ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (algebraMap R O r))
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {X Y Z : Over (Spec (.of R))} [GrpObj X] [GrpObj Y]
    (π : X ⟶ Z) (pr : I → (Z ⟶ Y)) (incl : schemeTorus R J ⟶ X)
    (c : schemeTorus K J ⟶ G) (a : I → (G ⟶ B))
    (e₀ : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X) [IsMonHom e₀.hom]
    (d₀ : B ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj Y) [IsMonHom d₀.hom]
    (hp : ∀ j, a j ≫ d₀.hom = e₀.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map (π ≫ pr j))
    (hc : c ≫ e₀.hom = torusLift R K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map incl) :
      let f := Spec.map (CommRingCat.ofHom (algebraMap R O))
      let F := Over.pullback f
      let tH := Spec.map (CommRingCat.ofHom (algebraMap O H))
      let inc := torusLift R O J ≫ F.map incl
      ∃ (e : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K H)))).obj G ≅ (Over.pullback tH).obj (F.obj X))
        (d : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K H)))).obj B ≅ (Over.pullback tH).obj (F.obj Y)),
        IsMonHom e.hom ∧ IsMonHom d.hom ∧
        e.hom.left ≫ pullback.fst (F.obj X).hom tH ≫ pullback.fst X.hom f =
          pullback.fst G.hom (Spec.map (CommRingCat.ofHom (algebraMap K H))) ≫ e₀.hom.left ≫ pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap R K))) ∧
        (∀ j, (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K H)))).map (a j) ≫ d.hom =
          e.hom ≫ (Over.pullback tH).map (F.map π ≫ F.map (pr j))) ∧
        torusLift K H J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K H)))).map c ≫ e.hom =
          torusLift O H J ≫ (Over.pullback tH).map inc := by
  exact goodOpenSquare_compare (U := Spec (.of K)) (V := Spec (.of O))
    (T := Spec (.of H)) (W := Spec (.of R)) (u := Spec.map (CommRingCat.ofHom (algebraMap R K))) (k := Spec.map (CommRingCat.ofHom (algebraMap K H)))
    (b := Spec.map (CommRingCat.ofHom (algebraMap R O))) (t := Spec.map (CommRingCat.ofHom (algebraMap O H))) (Dk := schemeTorus K J)
    (Do := schemeTorus O J) (Dh := schemeTorus H J) (A := schemeTorus R J)
    (G := G) (B := B) (X := X) (Y := Y) (Z := Z) (I := I)
    (goodOpenSpec_comm (R := R) (K := K) (O := O) (H := H) h)
    π pr a e₀ d₀ c incl (torusLift R K J) (torusLift R O J)
    (torusLift K H J) (torusLift O H J) hp hc
    (goodOpenRawTorus (R := R) (K := K) (O := O) (H := H) h J)

end Q484.Height



