import Q484.HeightFull.DescendKernelCoordinates
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 130000

theorem descendStageRingKernel {R S K J : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    {u : Spec (.of S) ⟶ Spec (.of R)} {k : Spec (.of K) ⟶ Spec (.of S)}
    {b : Spec (.of K) ⟶ Spec (.of R)}
    (w : k ≫ u = b)
    (fu : u = Spec.map (CommRingCat.ofHom (algebraMap R S))) (fk : k = Spec.map (CommRingCat.ofHom (algebraMap S K))) (fb : b = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (n : schemeTorus K J ≅ (Over.pullback b).obj (schemeTorus R J))
    (l : schemeTorus K J ⟶ (Over.pullback k).obj (schemeTorus S J))
    (hn : HEq n (torusBaseChangeIso R K J)) (hl : HEq l (torusLift S K J))
    (X : Over (Spec (.of R))) {G : Over (Spec (.of K))}
    (iso : G ≅ (Over.pullback b).obj X)
    (c : schemeTorus K J ⟶ G)
    (sq : descendSquare (X := schemeTorus R J) (Y := X) w
      (n.inv ≫ c ≫ iso.hom)) 
    {I : Type} [Finite I] {Y : Over (Spec (.of S))} {B : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)}
    (ker : IsPullback c (lineBase _) arrow 1)
    (π : (Over.pullback u).obj X ⟶ (∏ᶜ fun _ : I => Y))

    (d : B ≅ (Over.pullback k).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      (iso ≪≫ (goodOpenIso X _ _ _ w).symm).hom ≫ (Over.pullback k).map (π ≫ Pi.π (fun _ : I => Y) j))
    :
    letI := actionRankPi I Y
    ∃ incl : schemeTorus S J ⟶ (Over.pullback u).obj X,
      c ≫ (iso ≪≫ (goodOpenIso X u k b w).symm).hom = l ≫ (Over.pullback k).map incl ∧
      IsPullback ((Over.pullback k).map incl) ((Over.pullback k).map (lineBase _))
        ((Over.pullback k).map π) ((Over.pullback k).map (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y))) := by
  subst u k b
  have en := eq_of_heq hn
  have el := eq_of_heq hl
  subst n l
  letI := actionRankPi I Y
  letI : ∀ i, IsMonHom (Pi.π (fun _ : I => Y) i) := actionRankPi_hom I Y
  exact descendKernelSquareAt (X := X) (M := schemeTorus R J) w
    (torusBaseChangeIso R S J) (torusBaseChangeIso R K J) (torusBaseChangeIso S K J)
    (torusLift S K J) (torusBaseChangeIso_hom S K J) iso c
    (by rw [torusBaseChangeIso_hom, torusBaseChangeIso_hom]; exact descendTorusCoherence J h w)
    sq ker π 1 (actionRankPowerIso I d)
    ((descendProducts_iff arrow π (iso ≪≫ (goodOpenIso X _ _ _ w).symm) d).mp hp)
    (descendPowerOneDirect I d)
#print axioms descendStageRingKernel
end Q484.HeightFull
