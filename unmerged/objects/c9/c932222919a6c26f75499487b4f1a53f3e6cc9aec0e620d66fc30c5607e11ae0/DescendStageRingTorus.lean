import Q484.HeightFull.DescendKernelTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 80000
theorem descendStageRingTorus {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    [Algebra R S] [Algebra S K] [Algebra R K]
    (h : ∀ x : R, algebraMap S K (algebraMap R S x) = algebraMap R K x)
    {t : Spec (.of S) ⟶ Spec (.of R)} {k : Spec (.of K) ⟶ Spec (.of S)}
    {b : Spec (.of K) ⟶ Spec (.of R)}
    (w : k ≫ t = b)
    (ft : t = Spec.map (CommRingCat.ofHom (algebraMap R S)))
    (fk : k = Spec.map (CommRingCat.ofHom (algebraMap S K)))
    (fb : b = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (u : schemeTorus S J ⟶ (Over.pullback t).obj (schemeTorus R J))
    (v : schemeTorus K J ⟶ (Over.pullback k).obj (schemeTorus S J))
    (z : schemeTorus K J ⟶ (Over.pullback b).obj (schemeTorus R J))
    (hu : HEq u (torusBaseChangeIso R S J).hom)
    (hv : HEq v (torusLift S K J))
    (hz : HEq z (torusLift R K J))
    {X : Over (Spec (.of R))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback b).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus R J ⟶ X)
    (ht : c ≫ e.hom = z ≫ (Over.pullback b).map incl) :
    c ≫ (e ≪≫ (goodOpenIso X _ _ _ w).symm).hom =
      v ≫ (Over.pullback k).map (u ≫ (Over.pullback t).map incl) := by
  subst t k b
  have su := eq_of_heq hu
  have sv := eq_of_heq hv
  have sz := eq_of_heq hz
  subst u v z
  exact descendKernelTorusRing (R := R) (S := S) (K := K) (J := J) h w e c incl ht
#print axioms descendStageRingTorus
end Q484.HeightFull
