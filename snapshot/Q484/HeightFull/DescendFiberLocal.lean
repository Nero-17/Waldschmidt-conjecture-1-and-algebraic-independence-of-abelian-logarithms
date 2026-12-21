import Q484.HeightFull.DescendFiberValue
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {R K J I : Type} [CommRing R] [Field K] [Algebra R K]
  {G B W : Over (Spec (.of K))} [GrpObj G] {c : schemeTorus K J ⟶ G}
  {U : I → B.left.Opens} {sec : ∀ i, (U i).toScheme ⟶ G.left} {base : W ⟶ B}

theorem descendFiberPre {i : I} {x : W.left ⟶ (schemeTorus R J).left} {g : W ⟶ G}
    (h : descendFiberValue c U sec base i x g) {T : Over (Spec (.of K))} (f : T ⟶ W) :
    descendFiberValue c U sec (f ≫ base) i (f.left ≫ x) (f ≫ g) := by
  obtain ⟨l,s,q,hl,hs,hq,rfl⟩ := h
  refine ⟨f.left ≫ l,f ≫ s,f ≫ q,?_,?_,?_,?_⟩
  · rw [Category.assoc,hl]; rfl
  · change f.left ≫ s.left = _
    rw [hs,Category.assoc]
  · change (f.left ≫ q.left) ≫ _ = _
    rw [Category.assoc,hq]
  · rw [MonObj.comp_mul,Category.assoc]

theorem descendFiberLocal [GrpObj B] {π : G ⟶ B} [IsMonHom π]
    (ker : IsPullback c (lineBase _) π 1)
    (hsec : ∀ i, sec i ≫ π.left = (U i).ι)
    (i : I) (l : W.left ⟶ (U i).toScheme) (hl : l ≫ (U i).ι = base.left) :
    (∀ g : W ⟶ G, g ≫ π = base →
      ∃ x : W.left ⟶ (schemeTorus R J).left, x ≫ (schemeTorus R J).hom = W.hom ≫ goodOpenSpec R K ∧
        descendFiberValue c U sec base i x g) ∧
    (∀ x : W.left ⟶ (schemeTorus R J).left, x ≫ (schemeTorus R J).hom = W.hom ≫ goodOpenSpec R K →
      ∃ g : W ⟶ G, g ≫ π = base ∧ descendFiberValue c U sec base i x g) := by
  have hs : (l ≫ sec i) ≫ π.left = base.left := by rw [Category.assoc,hsec,hl]
  let s : W ⟶ G := Over.homMk (l ≫ sec i)
    (by rw [← Over.w π,← Category.assoc,hs,Over.w])
  have he : s ≫ π = base := Over.OverMorphism.ext hs
  have hz : IsPullback (Spec.map (CommRingCat.ofHom (torusScalar R K J)))
      (schemeTorus K J).hom (schemeTorus R J).hom (goodOpenSpec R K) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (torusScalar_pushout R K J)
  constructor
  · intro g hg
    have hw : (s⁻¹ * g) ≫ π = lineBase W ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B) := by
      rw [MonObj.mul_comp,GrpObj.inv_comp,he,hg,inv_mul_cancel,MonObj.comp_one]
    let q := ker.lift _ _ hw
    have hq : q ≫ c = s⁻¹ * g := ker.lift_fst _ _ hw
    refine ⟨q.left ≫ Spec.map (CommRingCat.ofHom (torusScalar R K J)),?_,
      ⟨l,s,q,hl,rfl,rfl,by rw [hq,mul_inv_cancel_left]⟩⟩
    rw [Category.assoc,hz.w,← Category.assoc,Over.w]
  · intro x hx
    let q : W ⟶ schemeTorus K J := Over.homMk (hz.lift _ _ hx) (hz.lift_snd _ _ hx)
    have hc : c ≫ π = 1 := ker.w.trans (MonObj.comp_one _)
    refine ⟨s * (q ≫ c),?_,⟨l,s,q,hl,rfl,hz.lift_fst _ _ hx,rfl⟩⟩
    rw [MonObj.mul_comp,he,Category.assoc,hc,MonObj.comp_one,mul_one]

#print axioms descendFiberPre
#print axioms descendFiberLocal
end Q484.HeightFull
