import Q484.HeightFull.DescendGraphEdge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {R K J I : Type} [CommRing R] [Field K] [Algebra R K]
  {G B W : Over (Spec (.of K))} [GrpObj G] (c : schemeTorus K J ⟶ G)
  (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left) (base : W ⟶ B)

def descendFiberValue (i : I) (x : W.left ⟶ (schemeTorus R J).left) (g : W ⟶ G) : Prop :=
  ∃ (l : W.left ⟶ (U i).toScheme) (s : W ⟶ G) (q : W ⟶ schemeTorus K J),
    l ≫ (U i).ι = base.left ∧ s.left = l ≫ sec i ∧
    q.left ≫ Spec.map (CommRingCat.ofHom (torusScalar R K J)) = x ∧ s * (q ≫ c) = g

theorem descendFiberInject [GrpObj B] {π : G ⟶ B}
    (ker : IsPullback c (lineBase _) π 1)
    (i : I) {x y : W.left ⟶ (schemeTorus R J).left} {g h : W ⟶ G}
    (hx : descendFiberValue c U sec base i x g)
    (hy : descendFiberValue c U sec base i y h) : x = y ↔ g = h := by
  obtain ⟨l,s,q,hl,hs,hq,rfl⟩ := hx
  obtain ⟨l',s',q',hl',hs',hq',rfl⟩ := hy
  have he : l' = l := (cancel_mono (U i).ι).mp (hl'.trans hl.symm)
  have ht : s' = s := Over.OverMorphism.ext (by rw [hs',hs,he])
  rw [ht,← hq,← hq']
  have hz : IsPullback (Spec.map (CommRingCat.ofHom (torusScalar R K J)))
      (schemeTorus K J).hom (schemeTorus R J).hom (goodOpenSpec R K) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (torusScalar_pushout R K J)
  constructor
  · intro h
    have e : q = q' := Over.OverMorphism.ext
      (hz.hom_ext h ((Over.w q).trans (Over.w q').symm))
    rw [e]
  · intro h
    have e : q = q' := ker.hom_ext (mul_left_cancel h) (lineBase_unique _ _)
    rw [e]

theorem descendFiberMatch [GrpObj B] {π : G ⟶ B}
    (ker : IsPullback c (lineBase _) π 1)
    (i j : I) {x y : W.left ⟶ (schemeTorus R J).left}
    (h : descendFiberEdge c U sec base i j x y) :
    ∃ g : W ⟶ G, descendFiberValue c U sec base i x g ∧
      ∀ (z : W.left ⟶ (schemeTorus R J).left) (w : W ⟶ G),
        descendFiberValue c U sec base j z w → (y = z ↔ g = w) := by
  obtain ⟨l,m,s,t,q,r,hl,hm,hs,ht,hq,hr,he⟩ := h
  refine ⟨s * (q ≫ c),⟨l,s,q,hl,hs,hq,rfl⟩,?_⟩
  intro z w hw
  exact descendFiberInject c U sec base ker j ⟨m,t,r,hm,ht,hr,he⟩ hw

#print axioms descendFiberInject
#print axioms descendFiberMatch
end Q484.HeightFull
