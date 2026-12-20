import Q484.HeightFull.DescendKernelTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000

theorem n6StageTorusMap {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (f : R →+* S) (g : S →+* K) (b : R →+* K)
    (h : ∀ x, g (f x) = b x)
    (w : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom b))
    {X : Over (Spec (.of R))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus R J ⟶ X)
    (ht : letI := b.toAlgebra
          c ≫ e.hom = torusLift R K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl) :
    letI := b.toAlgebra
    letI := g.toAlgebra
    letI := f.toAlgebra
    c ≫ (e ≪≫ (goodOpenIso X _ _ _ w).symm).hom =
      torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom g))).map
      ((torusBaseChangeIso R S J).hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom f))).map incl) :=
  @descendKernelTorusRing R S K J _ _ _ f.toAlgebra g.toAlgebra b.toAlgebra h w X G e c incl ht
theorem n6StageTorus {K J : Type} [Field K] [NumberField K]
    (i j : actionRankIndex K)
    {X : Over (Spec (.of (actionRankRing i)))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (descendTailBase i)).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus (actionRankRing i) J ⟶ X)
    (ht : letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
          c ≫ e.hom = torusLift (actionRankRing i) K J ≫
            (Over.pullback (descendTailBase i)).map incl) :
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  c ≫ (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm).hom =
    torusLift (actionRankRing (i ⊔ j)) K J ≫ (Over.pullback (descendTailBase (i ⊔ j))).map
      ((torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J).hom ≫
        (Over.pullback (descendNext i j)).map incl) :=
  n6StageTorusMap (actionRankTransition (show i ≤ i ⊔ j from le_sup_left))
    (actionRankIn (i ⊔ j)) (actionRankIn i)
    (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left)) (descendNextComm i j) e c incl ht

#print axioms n6StageTorus
end Q484.HeightFull

