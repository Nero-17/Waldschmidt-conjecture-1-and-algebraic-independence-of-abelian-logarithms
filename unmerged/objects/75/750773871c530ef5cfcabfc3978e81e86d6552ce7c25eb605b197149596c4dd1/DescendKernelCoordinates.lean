import Q484.HeightFull.DescendKernelApply
import Q484.HeightFull.DescendPowerKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 30000

theorem descendPowerOneDirect {R K : Type} [CommRing R] [Field K] [Algebra R K]
    (I : Type) [Finite I] {Y : Over (Spec (.of R))} {B : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    [GrpObj (∏ᶜ fun _ : I => Y)] [∀ i, IsMonHom (Pi.π (fun _ : I => Y) i)]
    (d : B ≅ (Over.pullback (goodOpenSpec R K)).obj Y) [IsMonHom d.hom] :
    (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => B)) ≫ (actionRankPowerIso I d).hom =
      (Functor.Monoidal.εIso (Over.pullback (goodOpenSpec R K))).hom ≫ (Over.pullback (goodOpenSpec R K)).map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)) := by
  apply (cancel_mono (piComparison (Over.pullback (goodOpenSpec R K)) (fun _ : I => Y))).mp
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc, piComparison, Pi.lift_comp_π]
  rw [actionRankPowerIso_hom_π, ← (Over.pullback (goodOpenSpec R K)).map_comp, ← Category.assoc,
    MonObj.one_comp, MonObj.one_comp, MonObj.one_comp, Functor.map_one, MonObj.comp_one]


def descendKernelCoordinates {R S K J : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : goodOpenSpec S K ≫ goodOpenSpec R S = goodOpenSpec R K)
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback (goodOpenSpec R K)).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      ((torusBaseChangeIso R K J).inv ≫ c ≫ iso.hom)) 
    {I : Type} [Finite I] {Y : Over (Spec (.of S))} {B : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : (Over.pullback (goodOpenSpec R S)).obj X ⟶ (∏ᶜ fun _ : I => Y))

    (d : B ≅ (Over.pullback (goodOpenSpec S K)).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      (iso ≪≫ (goodOpenIso X _ _ _ w).symm).hom ≫ (Over.pullback (goodOpenSpec S K)).map (π ≫ Pi.π (fun _ : I => Y) j))
    :=
  letI := actionRankPi I Y
  letI : ∀ i, IsMonHom (Pi.π (fun _ : I => Y) i) := actionRankPi_hom I Y
  descendKernelApply (R := R) (S := S) (K := K) (J := J) h w X (G := G) iso c sq
    ker π 1 (actionRankPowerIso I d)
    ((descendProducts_iff arrow π (iso ≪≫ (goodOpenIso X _ _ _ w).symm) d).mp hp)
    (descendPowerOneDirect I d)
#print axioms descendKernelCoordinates
end Q484.HeightFull


