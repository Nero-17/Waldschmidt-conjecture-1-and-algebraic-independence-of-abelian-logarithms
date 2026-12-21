import Q484.HeightFull.DescendTripleGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem descendEdgeIdentity {R K J I : Type} [CommRing R] [Field K] [NumberField K] [Algebra R K]
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B] {π : G ⟶ B}
    {c : schemeTorus K J ⟶ G} (ker : IsPullback c (lineBase _) π 1)
    (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left)
    (Z : Over (Spec (.of R))) [Flat Z.hom]
    (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    (m : actionRankIndex K) (β : Spec (.of (actionRankRing m)) ⟶ Spec (.of R))
    (A : Z.left.Opens) (i : I) :
    let v := (schemeTorus R J).hom
    let χ := pullback.fst β (descendStageX Z.hom v A)
    let x := descendStageV β Z.hom v A
    ∀ d : pullback β (descendStageX Z.hom v A) ⟶ pullback β (descendStageX Z.hom v A),
      d ≫ χ = χ → descendEdgeProof c U sec Z e m β A i i d → d ≫ x = x := by
  intro v χ x d hd edge
  have hv : Flat v := (actionRankFlatProducts Z J).2.2
  have hu : Flat (A.ι ≫ Z.hom) := by infer_instance
  have hu' : Flat (descendStageX Z.hom v A) := by unfold descendStageX; infer_instance
  have hχ : Flat χ := by unfold χ; infer_instance
  let W := Over.mk (pullback.snd χ (descendTailBase m))
  let p := pullback.fst χ (descendTailBase m)
  have hp : IsPullback p W.hom χ (descendTailBase m) := IsPullback.of_hasPullback _ _
  obtain ⟨base,_,he⟩ := edge W p hp.w
  have unit : descendFiberEdge c U sec base i i (p ≫ x) (p ≫ x) := by
    obtain ⟨l,_,s,_,q,_,hl,_,hs,_,hq,_,_⟩ := he
    exact ⟨l,l,s,s,q,q,hl,hl,hs,hs,hq,hq,rfl⟩
  have hx : x ≫ v = χ ≫ β := by
    unfold x descendStageV χ
    rw [Category.assoc,← pullback.condition]
    exact (pullback.condition (f := β) (g := descendStageX Z.hom v A)).symm
  exact descendStageTriangle ker U sec base i i i m hp (p ≫ x) (p ≫ x) (d ≫ x) x
    (by change (d ≫ x) ≫ v = x ≫ v; rw [Category.assoc,hx,← Category.assoc,hd]) unit he unit

#print axioms descendEdgeIdentity
end Q484.HeightFull
