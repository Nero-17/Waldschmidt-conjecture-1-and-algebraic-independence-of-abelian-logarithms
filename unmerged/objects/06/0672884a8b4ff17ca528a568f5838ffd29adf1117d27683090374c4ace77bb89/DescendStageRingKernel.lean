import Q484.HeightFull.DescendKernelCoordinates
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option pp.proofs false
set_option maxHeartbeats 130000

theorem descendStageRingCohRaw {R S K : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K] (J : Type)
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : goodOpenSpec S K ≫ goodOpenSpec R S = goodOpenSpec R K) :
    (torusLift S K J ≫ (Over.pullback (goodOpenSpec S K)).map (torusBaseChangeIso R S J).hom) ≫
      (goodOpenIso (schemeTorus R J) _ _ _ w).hom = (torusBaseChangeIso R K J).hom := by
  rw [torusBaseChangeIso_hom, torusBaseChangeIso_hom]
  exact descendTorusCoherence J h w

theorem descendStageRingCoherence {R S K J : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    {u : Spec (.of S) ⟶ Spec (.of R)} {k : Spec (.of K) ⟶ Spec (.of S)}
    {b : Spec (.of K) ⟶ Spec (.of R)}
    (w : k ≫ u = b)
    (fu : u = goodOpenSpec R S) (fk : k = goodOpenSpec S K) (fb : b = goodOpenSpec R K)
    (n : schemeTorus K J ≅ (Over.pullback b).obj (schemeTorus R J))
    (l : schemeTorus K J ⟶ (Over.pullback k).obj (schemeTorus S J))
    (hn : HEq n (torusBaseChangeIso R K J)) (hl : HEq l (torusLift S K J))
    :
    ∃ (m : schemeTorus S J ≅ (Over.pullback u).obj (schemeTorus R J))
      (t : schemeTorus K J ≅ (Over.pullback k).obj (schemeTorus S J)),
      t.hom = l ∧ (l ≫ (Over.pullback k).map m.hom) ≫
        (goodOpenIso (schemeTorus R J) u k b w).hom = n.hom := by
  subst u k b
  have en := eq_of_heq hn
  have el := eq_of_heq hl
  subst n l
  refine ⟨torusBaseChangeIso R S J,torusBaseChangeIso S K J,torusBaseChangeIso_hom S K J,?_⟩
  exact descendStageRingCohRaw J h w

theorem descendStageRingPower {S K : Type} [CommRing S] [Field K] [Algebra S K]
    {k : Spec (.of K) ⟶ Spec (.of S)} (fk : k = goodOpenSpec S K)
    {A : Over (Spec (.of S))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback k).obj A)
    {I : Type} [Finite I] {Y : Over (Spec (.of S))} {B : Over (Spec (.of K))}
    [GrpObj Y] [IsCommMonObj Y] [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    {arrow : G ⟶ (∏ᶜ fun _ : I => B)}
    (π : A ⟶ (∏ᶜ fun _ : I => Y))
    (d : B ≅ (Over.pullback k).obj Y) [IsMonHom d.hom]
    (hp : ∀ j, (arrow ≫ Pi.π (fun _ : I => B) j) ≫ d.hom =
      e.hom ≫ (Over.pullback k).map (π ≫ Pi.π (fun _ : I => Y) j)) :
    letI := actionRankPi I Y
    ∃ D : (∏ᶜ fun _ : I => B) ≅ (Over.pullback k).obj (∏ᶜ fun _ : I => Y),
      arrow ≫ D.hom = e.hom ≫ (Over.pullback k).map π ∧
      (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => B)) ≫ D.hom =
        (Functor.Monoidal.εIso (Over.pullback k)).hom ≫ (Over.pullback k).map
          (1 : Over.mk (𝟙 _) ⟶ (∏ᶜ fun _ : I => Y)) := by
  subst k
  letI := actionRankPi I Y
  letI : ∀ i, IsMonHom (Pi.π (fun _ : I => Y) i) := actionRankPi_hom I Y
  exact ⟨actionRankPowerIso I d,(descendProducts_iff arrow π e d).mp hp,descendPowerOneDirect I d⟩

theorem descendStageRingKernel {R S K J : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    {u : Spec (.of S) ⟶ Spec (.of R)} {k : Spec (.of K) ⟶ Spec (.of S)}
    {b : Spec (.of K) ⟶ Spec (.of R)}
    (w : k ≫ u = b)
    (fu : u = goodOpenSpec R S) (fk : k = goodOpenSpec S K) (fb : b = goodOpenSpec R K)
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
  obtain ⟨m,t,ht,coh⟩ := descendStageRingCoherence (R := R) (S := S) (K := K) (J := J) h w fu fk fb n l hn hl
  obtain ⟨D,hd,hz⟩ := descendStageRingPower (S := S) (K := K) fk (iso ≪≫ (goodOpenIso X u k b w).symm) (arrow := arrow) π d hp
  letI := actionRankPi I Y
  exact descendKernelSquareAt (X := X) (M := schemeTorus R J) w m n t l ht iso c coh sq ker π 1 D hd hz
#print axioms descendStageRingKernel
end Q484.HeightFull
