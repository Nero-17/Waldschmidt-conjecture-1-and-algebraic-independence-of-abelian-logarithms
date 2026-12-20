import Q484.HeightFull.DescendTorusTransport
import Q484.HeightFull.DescendOverTriangle
import Q484.HeightFull.DescendKernelEnd
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 95000

theorem descendKernelTorusRing {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    (w : Spec.map (CommRingCat.ofHom (algebraMap S K)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    {X : Over (Spec (.of R))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus R J ⟶ X)
    (ht : c ≫ e.hom = torusLift R K J ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).map incl) :
    c ≫ (e ≪≫ (goodOpenIso X _ _ _ w).symm).hom =
      torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap S K)))).map
        ((torusBaseChangeIso R S J).hom ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map incl) := by
  refine descendTorusTransport h w X e c
    ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map incl) ?_
  rw [ht, ← torusBaseChangeIso_hom, Iso.inv_hom_id_assoc]
  exact descendOverNatural w incl

theorem descendKernelTorus {K J : Type} [Field K] [NumberField K]
    (i j : actionRankIndex K)
    {X : Over (Spec (.of (actionRankRing i)))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (descendTailBase i)).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus (actionRankRing i) J ⟶ X)
    (ht : letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
          c ≫ e.hom = torusLift (actionRankRing i) K J ≫
            (Over.pullback (descendTailBase i)).map incl) :
    letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
    letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
      (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
    let F := Over.pullback (descendNext i j)
    let u := (torusBaseChangeIso (actionRankRing i) (actionRankRing (i ⊔ j)) J).hom ≫ F.map incl
    c ≫ (e ≪≫ (goodOpenIso X _ _ _ (descendNextComm i j)).symm).hom =
      torusLift (actionRankRing (i ⊔ j)) K J ≫ (Over.pullback (descendTailBase (i ⊔ j))).map u := by
  letI : Algebra (actionRankRing i) K := (actionRankIn i).toAlgebra
  letI : Algebra (actionRankRing (i ⊔ j)) K := (actionRankIn (i ⊔ j)).toAlgebra
  letI : Algebra (actionRankRing i) (actionRankRing (i ⊔ j)) :=
    (actionRankTransition (show i ≤ i ⊔ j from le_sup_left)).toAlgebra
  exact descendKernelTorusRing (R := actionRankRing i) (S := actionRankRing (i ⊔ j))
    (K := K) (J := J) (actionRankIn_transition_apply (show i ≤ i ⊔ j from le_sup_left))
    (descendNextComm i j) e c incl ht

#print axioms descendKernelTorus
end Q484.HeightFull
