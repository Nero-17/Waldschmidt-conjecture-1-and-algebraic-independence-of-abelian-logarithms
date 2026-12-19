import Q484.HeightFull.DescendFiberEdge
import Q484.HeightFull.DescendStageEqual
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem descendStageTriangle {R K J I : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
    {G B W : Over (Spec (.of K))} [GrpObj G] [GrpObj B] {π : G ⟶ B}
    {c : schemeTorus K J ⟶ G} (ker : IsPullback c (lineBase _) π 1)
    (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left) (base : W ⟶ B)
    (i j k : I) (m : actionRankIndex K) {X : Scheme.{0}}
    {p : W.left ⟶ X} {u : X ⟶ Spec (.of (actionRankRing m))} [Flat u]
    (hp : IsPullback p W.hom u (descendTailBase m))
    (x y : W.left ⟶ (schemeTorus R J).left) (a b : X ⟶ (schemeTorus R J).left)
    (hw : a ≫ (schemeTorus R J).hom = b ≫ (schemeTorus R J).hom)
    (hij : descendFiberEdge c U sec base i j x y)
    (hjk : descendFiberEdge c U sec base j k y (p ≫ a))
    (hik : descendFiberEdge c U sec base i k x (p ≫ b)) : a = b := by
  have hsep : IsSeparated (schemeTorus R J).hom := by
    change IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap R (torusRing R J))))
    infer_instance
  exact descendStageEqual m hp _ a b hw
    (descendFiberTriangle c U sec base ker i j k x y _ _ hij hjk hik)

#print axioms descendStageTriangle
end Q484.HeightFull
