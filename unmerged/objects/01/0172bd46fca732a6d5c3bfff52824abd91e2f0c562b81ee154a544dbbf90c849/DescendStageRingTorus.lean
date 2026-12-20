import Q484.HeightFull.DescendKernelTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 70000
theorem descendStageRingTorus {R S K J : Type} [CommRing R] [CommRing S] [CommRing K]
    (f : R →+* S) (g : S →+* K) (b : R →+* K)
    (h : ∀ x, g (f x) = b x)
    (w : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom b))
    {X : Over (Spec (.of R))} {G : Over (Spec (.of K))}
    (e : G ≅ (Over.pullback (Spec.map (CommRingCat.ofHom b))).obj X)
    (c : schemeTorus K J ⟶ G) (incl : schemeTorus R J ⟶ X)
    (ht : letI := b.toAlgebra
          c ≫ e.hom = torusLift R K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom b))).map incl) :
    letI := f.toAlgebra
    letI := g.toAlgebra
    c ≫ (e ≪≫ (goodOpenIso X _ _ _ w).symm).hom =
      torusLift S K J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom g))).map
        ((torusBaseChangeIso R S J).hom ≫
          (Over.pullback (Spec.map (CommRingCat.ofHom f))).map incl) := by
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := b.toAlgebra
  exact descendKernelTorusRing (R := R) (S := S) (K := K) (J := J) h w e c incl ht
#print axioms descendStageRingTorus
end Q484.HeightFull
