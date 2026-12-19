import Q484.HeightFull.DescendFiberPair
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {R K J I : Type} [CommRing R] [Field K] [Algebra R K]
  {G B W : Over (Spec (.of K))} [GrpObj G] (c : schemeTorus K J ⟶ G)
  (U : I → B.left.Opens) (sec : ∀ i, (U i).toScheme ⟶ G.left) (base : W ⟶ B)

def descendFiberEdge (i j : I) (x y : W.left ⟶ (schemeTorus R J).left) : Prop :=
  ∃ (li : W.left ⟶ (U i).toScheme) (lj : W.left ⟶ (U j).toScheme)
    (si sj : W ⟶ G) (qi qj : W ⟶ schemeTorus K J),
    li ≫ (U i).ι = base.left ∧ lj ≫ (U j).ι = base.left ∧
    si.left = li ≫ sec i ∧ sj.left = lj ≫ sec j ∧
    qi.left ≫ Spec.map (CommRingCat.ofHom (torusScalar R K J)) = x ∧
    qj.left ≫ Spec.map (CommRingCat.ofHom (torusScalar R K J)) = y ∧
    sj * (qj ≫ c) = si * (qi ≫ c)

theorem descendFiberTriangle [GrpObj B] {π : G ⟶ B}
    (ker : IsPullback c (lineBase _) π 1) (i j k : I)
    (x y z z' : W.left ⟶ (schemeTorus R J).left)
    (hij : descendFiberEdge c U sec base i j x y)
    (hjk : descendFiberEdge c U sec base j k y z)
    (hik : descendFiberEdge c U sec base i k x z') : z = z' := by
  obtain ⟨li,lj,si,sj,qi,qj,hi,hj,hsi,hsj,hqi,hqj,eij⟩ := hij
  obtain ⟨lj',lk,sj',sk,qj',qk,hj',hk,hsj',hsk,hqj',hqk,ejk⟩ := hjk
  obtain ⟨li',lk',si',sk',qi',qk',hi',hk',hsi',hsk',hqi',hqk',eik⟩ := hik
  have hs (r : I) (l m : W.left ⟶ (U r).toScheme) (s t : W ⟶ G)
      (a : l ≫ (U r).ι = base.left) (b : m ≫ (U r).ι = base.left)
      (h : s.left = l ≫ sec r) (g : t.left = m ≫ sec r) : s = t := by
    have he : l = m := (cancel_mono (U r).ι).mp (a.trans b.symm)
    apply Over.OverMorphism.ext
    rw [h,g,he]
  have hz : IsPullback (Spec.map (CommRingCat.ofHom (torusScalar R K J)))
      (schemeTorus K J).hom (schemeTorus R J).hom (goodOpenSpec R K) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (torusScalar_pushout R K J)
  have hqi'': qi' = qi := Over.OverMorphism.ext
    (hz.hom_ext (hqi'.trans hqi.symm) ((Over.w qi').trans (Over.w qi).symm))
  have hqj'': qj' = qj := Over.OverMorphism.ext
    (hz.hom_ext (hqj'.trans hqj.symm) ((Over.w qj').trans (Over.w qj).symm))
  rw [hs j lj' lj sj' sj hj' hj hsj' hsj,hqj'',eij] at ejk
  rw [hs i li' li si' si hi' hi hsi' hsi,hs k lk' lk sk' sk hk' hk hsk' hsk,hqi''] at eik
  have he : qk = qk' := ker.hom_ext (mul_left_cancel (ejk.trans eik.symm))
    (lineBase_unique _ _)
  rw [← hqk,← hqk',he]

#print axioms descendFiberTriangle
end Q484.HeightFull
