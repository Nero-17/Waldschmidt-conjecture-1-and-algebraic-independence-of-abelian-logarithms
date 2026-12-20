import Q484.HeightFull.N6Spread
import Q484.HeightFull.DescendPowerProjection
import Q484.HeightFull.DescendProjectionTail
import Q484.HeightFull.DescendPowerStageFst
import Q484.HeightFull.DescendCoordinate
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 190000

theorem n6SpreadPower {R K I : Type} [CommRing R] [Field K] [Algebra R K] [Finite I]
    {T : Scheme.{0}} {β : T ⟶ Spec (.of R)} {k : Spec (.of K) ⟶ T}
    (h : k ≫ β = goodOpenSpec R K) {X : Over T} {Y : Over (Spec (.of R))}
    {G B : Over (Spec (.of K))} (arrow : G ⟶ (∏ᶜ fun _ : I => B))
    (π : X ⟶ Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom))
    (e : G ≅ (Over.pullback k).obj X) (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y)
    (hp : e.hom.left ≫ pullback.fst X.hom k ≫ π.left ≫ pullback.snd β (∏ᶜ fun _ : I => Y).hom =
      arrow.left ≫ (actionRankPowerIso I d).hom.left ≫
        pullback.fst (∏ᶜ fun _ : I => Y).hom (goodOpenSpec R K)) {U : Scheme.{0}}
    (u : U ⟶ T) (l : Spec (.of K) ⟶ U) (hl : l ≫ u = k) :
    ∃ q : (Over.pullback u).obj X ⟶
        (∏ᶜ fun _ : I => (Over.pullback u).obj ((Over.pullback β).obj Y)), ∀ j : I,
    (arrow ≫ Pi.π (fun _ : I => B) j) ≫
      ((d ≪≫ (goodOpenIso Y β k _ h).symm) ≪≫
        (goodOpenIso ((Over.pullback β).obj Y) u l k hl).symm).hom =
    (e ≪≫ (goodOpenIso X u l k hl).symm).hom ≫
      (Over.pullback l).map (q ≫ Pi.π (fun _ : I =>
        (Over.pullback u).obj ((Over.pullback β).obj Y)) j) := by
  refine ⟨Pi.lift (fun j : I => (Over.pullback u).map ((π ≫ (descendPowerStage β I Y).inv) ≫
        Pi.π (fun _ : I => (Over.pullback β).obj Y) j)), ?_⟩
  intro j
  simp only [Pi.lift_π_apply]
  exact n6Spread h arrow π e d hp u l hl j

#print axioms n6SpreadPower
end Q484.HeightFull

