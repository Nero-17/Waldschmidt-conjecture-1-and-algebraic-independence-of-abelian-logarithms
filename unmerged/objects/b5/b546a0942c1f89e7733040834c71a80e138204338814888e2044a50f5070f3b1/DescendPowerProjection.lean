import Q484.HeightFull.DescendPowerStageFst
import Q484.HeightFull.DescendCoordinate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 190000

theorem descendPowerProjection {R K I : Type} [CommRing R] [Field K] [Algebra R K] [Finite I]
    {T : Scheme.{0}} {β : T ⟶ Spec (.of R)} {k : Spec (.of K) ⟶ T}
    (h : k ≫ β = goodOpenSpec R K) {X : Over T} {Y : Over (Spec (.of R))}
    {G B : Over (Spec (.of K))} (arrow : G ⟶ (∏ᶜ fun _ : I => B))
    (π : X ⟶ Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom))
    (e : G ≅ (Over.pullback k).obj X) (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y)
    (hp : e.hom.left ≫ pullback.fst X.hom k ≫ π.left ≫ pullback.snd β (∏ᶜ fun _ : I => Y).hom =
      arrow.left ≫ (actionRankPowerIso I d).hom.left ≫
        pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R K)) (j : I) :
    (arrow ≫ Pi.π (fun _ : I => B) j) ≫ (d ≪≫ (goodOpenIso Y β k _ h).symm).hom =
      e.hom ≫ (Over.pullback k).map ((π ≫ (descendPowerStage β I Y).inv) ≫
        Pi.π (fun _ : I => (Over.pullback β).obj Y) j) := by
  apply descendCoordinate h
  have hm := congrArg (fun f => f ≫ (Pi.π (fun _ : I => Y) j).left) hp
  have hf : ((Over.pullback (goodOpenSpec R K)).map (Pi.π (fun _ : I => Y) j)).left ≫
      pullback.fst Y.hom (goodOpenSpec R K) =
      pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R K) ≫
        (Pi.π (fun _ : I => Y) j).left := pullback.lift_fst _ _ _
  simp only [Category.assoc] at hm
  simp only [Over.comp_left, Category.assoc, descendPowerStage_fst, hm]
  rw [← hf, ← Category.assoc (actionRankPowerIso I d).hom.left,
    ← Over.comp_left, actionRankPowerIso_hom_π, Over.comp_left, Category.assoc]

#print axioms descendPowerProjection
end Q484.HeightFull
