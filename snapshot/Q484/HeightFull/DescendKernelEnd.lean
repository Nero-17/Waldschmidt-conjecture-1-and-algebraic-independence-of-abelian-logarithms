import Q484.HeightFull.DescendJoinKernel
import Q484.HeightFull.DescendPowerOneRing
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 480000

theorem descendKernelEnd {K I J : Type} [Field K] [NumberField K] [Finite I] [Finite J]
    (i : actionRankIndex K) {X Y : Over (Spec (.of (actionRankRing i)))}
    [GrpObj Y] [IsCommMonObj Y] [IsSeparated (∏ᶜ fun _ : I => Y).hom]
    (π : X ⟶ (∏ᶜ fun _ : I => Y)) [Flat π.left] [IsSeparated π.left]
    [QuasiCompact π.left] [LocallyOfFiniteType π.left]
    (incl : schemeTorus (actionRankRing i) J ⟶ X)
    (ker : letI := actionRankPi I Y
           let F := Over.pullback (descendTailBase i)
           IsPullback (F.map incl) (F.map (lineBase _)) (F.map π)
             (F.map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)))) :
    ∀ᶠ j in atTop,
      letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
        (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
      let F := Over.pullback (descendNext i j)
      letI := actionRankPi I (F.obj Y)
      let p := F.map π ≫ (descendProducts (descendNext i j) I Y).inv
      let u := (torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J).hom ≫ F.map incl
      ∀ h : u ≫ p = lineBase _ ≫ (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => F.obj Y)),
        IsIso (pullback.lift u (lineBase _) h) := by
  letI := actionRankPi I Y
  refine (descendJoinKernel i π incl 1 ker).mono ?_
  intro j hj
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  let F := Over.pullback (descendNext i j)
  letI := actionRankPi I (F.obj Y)
  exact hj (torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J)
    (descendProducts (descendNext i j) I Y)
    (F.map π ≫ (descendProducts (descendNext i j) I Y).inv) 1
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (descendPowerOneRing (descendNext i j) I Y)

#print axioms descendKernelEnd
end Q484.HeightFull
