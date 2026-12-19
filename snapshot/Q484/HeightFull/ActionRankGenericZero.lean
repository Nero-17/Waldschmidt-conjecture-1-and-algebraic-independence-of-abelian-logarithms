import Q484.HeightFull.ActionRankProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
theorem actionRankGenericZero {I R K : Type} [LinearOrder I] [Fintype I]
    [CommRing R] [Field K] [Algebra R K]
    {G B₀ : Over (Spec (.of K))} [GrpObj B₀] [GrpObj (∏ᶜ fun _ : I => B₀)]
    [∀ i, IsMonHom (Pi.π (fun _ : I => B₀) i)]
    {X Y : Over (Spec (.of R))} [GrpObj Y] [IsCommMonObj Y]
    [Epi (torusLift R K (PairIndex I))]
    (arrow : G ⟶ (∏ᶜ fun _ : I => B₀)) (c : schemeTorus K (PairIndex I) ⟶ G)
    (hw : c ≫ arrow = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => B₀)))
    (π : X ⟶ (∏ᶜ fun _ : I => Y)) (incl : schemeTorus R (PairIndex I) ⟶ X)
    (e₀ : G ≅ (Over.pullback (goodOpenSpec R K)).obj X)
    (d₀ : B₀ ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d₀.hom]
    (hproj : ∀ j, (arrow ≫ Pi.π (fun _ : I => B₀) j) ≫ d₀.hom = e₀.hom ≫
      (Over.pullback (goodOpenSpec R K)).map (π ≫ Pi.π (fun _ : I => Y) j))
    (htor : c ≫ e₀.hom = torusLift R K (PairIndex I) ≫
      (Over.pullback (goodOpenSpec R K)).map incl) (j : I) :
    (Over.pullback (goodOpenSpec R K)).map (incl ≫ (π ≫ Pi.π (fun _ : I => Y) j)) =
      (Over.pullback (goodOpenSpec R K)).map (lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ Y)) := by
  apply (cancel_epi (torusLift R K (PairIndex I))).mp
  rw [Functor.map_comp, ← Category.assoc, ← htor, Category.assoc, ← hproj j,
    ← Category.assoc, ← Category.assoc, hw, MonObj.comp_one, MonObj.one_comp,
    MonObj.one_comp, MonObj.comp_one, Functor.map_one, MonObj.comp_one]

#print axioms actionRankGenericZero
end Q484.HeightFull
