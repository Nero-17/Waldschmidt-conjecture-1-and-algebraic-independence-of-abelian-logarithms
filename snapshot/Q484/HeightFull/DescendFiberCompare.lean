import Q484.HeightFull.DescendFiberValue
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem descendFiberCompare {R K J I : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
    {G B W : Over (Spec (.of K))} [GrpObj G] [GrpObj B] {π : G ⟶ B}
    {c : schemeTorus K J ⟶ G} (ker : IsPullback c (lineBase _) π 1)
    (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left)
    (Z : Over (Spec (.of R))) (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (m : actionRankIndex K) (β : Spec (.of (actionRankRing m)) ⟶ Spec (.of R))
    (A : Z.left.Opens) (i j : I)
    (d : pullback β (descendStageX Z.hom (schemeTorus R J).hom A) ⟶
      pullback β (descendStageX Z.hom (schemeTorus R J).hom A))
    (edge : descendEdgeProof c U sec Z e m β A i j d)
    (base : W ⟶ B) (χ : W.left ⟶ Spec (.of (actionRankRing m))) (r : W.left ⟶ Z.left)
    (hχ : χ = W.hom ≫ descendTailBase m)
    (hr : (base ≫ e.hom).left ≫ pullback.fst Z.hom (goodOpenSpec R K) = r)
    (x y z : W.left ⟶ (schemeTorus R J).left) (g w : W ⟶ G)
    (graph : descendActionGraph β Z.hom (schemeTorus R J).hom A d χ r x y)
    (hx : descendFiberValue c U sec base i x g)
    (hz : descendFiberValue c U sec base j z w) : y = z ↔ g = w := by
  obtain ⟨a,ha,he⟩ := descendGraphEdge c U sec Z e m β A i j d edge (W := W)
    χ r (𝟙 _) (by rw [Category.id_comp,hχ]) x y graph
  rw [Category.id_comp] at ha
  rw [Category.id_comp,Category.id_comp,descendTripleBase e a base (ha.trans hr.symm)] at he
  obtain ⟨u,hu,eq⟩ := descendFiberMatch c U sec base ker i j he
  have hgu := (descendFiberInject c U sec base ker i hx hu).mp rfl
  rw [hgu]
  exact eq z w hz

#print axioms descendFiberCompare
end Q484.HeightFull
