import Q484.HeightFull.DescendGroupIncl
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

section
variable {K : Type} [Field K] [NumberField K] (i j : actionRankIndex K)
local noncomputable instance : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
local noncomputable instance : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) := (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
def descendInclKernel
    (X : Over (Spec (.of (actionRankRing i)))) [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    [Flat X.hom] [IsSeparated X.hom]
    {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
    (iso : G ≅ (Over.pullback (descendTailBase i)).obj X)
    {J : Type} (c : schemeTorus K J ⟶ G)

    {I : Type} [Finite I] {Y : Over (Spec (.of (actionRankRing (i ⊔ j))))}
    [GrpObj Y] [IsCommMonObj Y] {B : Over (Spec (.of K))} [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ a, IsMonHom (Pi.π (fun _ : I => B) a)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : (Over.pullback (goodOpenSpec (actionRankRing i) (actionRankRing (i ⊔ j)))).obj X ⟶ (∏ᶜ fun _ : I => Y))
    (d : B ≅ (Over.pullback (goodOpenSpec (actionRankRing (i ⊔ j)) K)).obj Y) [hd : IsMonHom d.hom]
    (hp : ∀ a, (arrow ≫ Pi.π (fun _ : I => B) a) ≫ d.hom =
      (iso ≪≫ (goodOpenIso X (goodOpenSpec (actionRankRing i) (actionRankRing (i ⊔ j))) (goodOpenSpec (actionRankRing (i ⊔ j)) K) (goodOpenSpec (actionRankRing i) K) (descendNextComm i j)).symm).hom ≫
      (Over.pullback (goodOpenSpec (actionRankRing (i ⊔ j)) K)).map (π ≫ Pi.π (fun _ : I => Y) a))
    (h : descendConsequent (descendInclProof i X iso c j)) :=
  descendPowerKernel (R := actionRankRing (i ⊔ j)) (K := K)
    (I := I) (J := J) (X := (Over.pullback (goodOpenSpec (actionRankRing i) (actionRankRing (i ⊔ j)))).obj X) (Y := Y)
    ker π (Classical.choose h) (iso ≪≫ (goodOpenIso X (goodOpenSpec (actionRankRing i) (actionRankRing (i ⊔ j))) (goodOpenSpec (actionRankRing (i ⊔ j)) K) (goodOpenSpec (actionRankRing i) K) (descendNextComm i j)).symm) d hp (Classical.choose_spec h)
end
#print axioms descendInclKernel
end Q484.HeightFull




