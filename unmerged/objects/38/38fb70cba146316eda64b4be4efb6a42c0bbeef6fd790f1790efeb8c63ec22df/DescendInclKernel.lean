import Q484.HeightFull.DescendGroupIncl
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

def descendInclKernel {R K I J : Type} [CommRing R] [Field K] [Algebra R K] [Finite I]
    {Y X : Over (Spec (.of R))} {B G : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)} {c : schemeTorus K J ⟶ G}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : X ⟶ (∏ᶜ fun _ : I => Y))
    (e : G ≅ (Over.pullback (goodOpenSpec R K)).obj X)
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      e.hom ≫ (Over.pullback (goodOpenSpec R K)).map (π ≫ Pi.π (fun _ : I => Y) j))
    (hi : ∃ incl : schemeTorus R J ⟶ X,
      c ≫ e.hom = torusLift R K J ≫ (Over.pullback (goodOpenSpec R K)).map incl) :=
  Exists.imp (fun incl ht => And.intro ht (descendPowerKernel (R := R) (K := K)
    (I := I) (J := J) (X := X) (Y := Y) ker π incl e d hp ht)) hi
#print axioms descendInclKernel
end Q484.HeightFull
