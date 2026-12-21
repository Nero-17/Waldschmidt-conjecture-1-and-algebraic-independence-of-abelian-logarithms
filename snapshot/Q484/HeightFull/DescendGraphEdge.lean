import Q484.HeightFull.DescendActionGraph
import Q484.HeightFull.DescendStageTriangle
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {R K J I : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
  {G B : Over (Spec (.of K))} [GrpObj G] (c : schemeTorus K J ⟶ G)
  (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left)
  (Z : Over (Spec (.of R))) (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
  (m : actionRankIndex K) (β : Spec (.of (actionRankRing m)) ⟶ Spec (.of R))
  (A : Z.left.Opens) (i j : I)
  (d : pullback β (descendStageX Z.hom (schemeTorus R J).hom A) ⟶
    pullback β (descendStageX Z.hom (schemeTorus R J).hom A))

def descendEdgeProof : Prop :=
  ∀ (W : Over (Spec (.of K)))
    (g : W.left ⟶ pullback β (descendStageX Z.hom (schemeTorus R J).hom A)),
    g ≫ pullback.fst β _ = W.hom ≫ descendTailBase m →
    ∃ base : W ⟶ B,
      (base ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) =
        g ≫ descendStageR β Z.hom (schemeTorus R J).hom A ∧
      descendFiberEdge c U sec base i j
        (g ≫ descendStageV β Z.hom (schemeTorus R J).hom A)
        (g ≫ d ≫ descendStageV β Z.hom (schemeTorus R J).hom A)

theorem descendGraphEdge (edge : descendEdgeProof c U sec Z e m β A i j d)
    {W : Over (Spec (.of K))} {X : Scheme.{0}} (χ : X ⟶ Spec (.of (actionRankRing m)))
    (r : X ⟶ Z.left) (p : W.left ⟶ X) (hp : p ≫ χ = W.hom ≫ descendTailBase m)
    (x y : X ⟶ (schemeTorus R J).left)
    (h : descendActionGraph β Z.hom (schemeTorus R J).hom A d χ r x y) :
    ∃ base : W ⟶ B, (base ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) = p ≫ r ∧
      descendFiberEdge c U sec base i j (p ≫ x) (p ≫ y) := by
  obtain ⟨g,hg,hr,hx,hy⟩ := h
  obtain ⟨base,hb,he⟩ := edge W (p ≫ g) (by rw [Category.assoc,hg,hp])
  rw [Category.assoc,hr] at hb
  rw [Category.assoc,hx,Category.assoc,hy] at he
  exact ⟨base,hb,he⟩

#print axioms descendGraphEdge
end Q484.HeightFull
