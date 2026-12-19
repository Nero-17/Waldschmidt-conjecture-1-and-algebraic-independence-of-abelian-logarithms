import Q484.HeightFull.DescendFiberSections
import Q484.HeightFull.GoodOpenTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem descendFiberPair {K : Type} [Field K]
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {π : G ⟶ B} [IsMonHom π] {J : Type} {c : schemeTorus K J ⟶ G}
    (ker : IsPullback c (lineBase _) π 1)
    {R : Type} [CommRing R] [Algebra R K] (Z : Over (Spec (.of R)))
    (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    {I : Type} (U : I → B.left.Opens) (V : I → Z.left.Opens)
    (hV : ∀ i, (pullback.fst Z.hom (goodOpenSpec R K)) ⁻¹ᵁ V i = e.inv.left ⁻¹ᵁ U i)
    (sec : ∀ i, (U i).toScheme ⟶ G.left) (hsec : ∀ i, sec i ≫ π.left = (U i).ι)
    (i j : I) :
    let b := goodOpenSpec R K
    let A := V i ⊓ V j
    let u := A.ι ≫ Z.hom
    let v := (schemeTorus R J).hom
    let x := pullback.fst u v ≫ u
    let F := Over.mk (pullback.fst b u)
    let P := Over.mk (pullback.fst b x)
    ∃ (s t : F ⟶ G) (w : P ⟶ F) (q : P ⟶ schemeTorus K J)
      (d : pullback b x ⟶ pullback b x),
      s ≫ π = t ≫ π ∧
      (s ≫ π ≫ e.hom).left ≫ pullback.fst Z.hom b = pullback.snd b u ≫ A.ι ∧
      w.left ≫ pullback.snd b u = pullback.snd b x ≫ pullback.fst u v ∧
      q.left ≫ Spec.map (CommRingCat.ofHom (torusScalar R K J)) =
        pullback.snd b x ≫ pullback.snd u v ∧
      d ≫ pullback.fst b x = pullback.fst b x ∧
      d ≫ w.left = w.left ∧
      d ≫ ((w ≫ s) * (q ≫ c)).left = ((w ≫ t) * (q ≫ c)).left ∧
      (∃ l : F.left ⟶ (U i).toScheme, l ≫ (U i).ι = (s ≫ π).left ∧ s.left = l ≫ sec i) ∧
      (∃ l : F.left ⟶ (U j).toScheme, l ≫ (U j).ι = (t ≫ π).left ∧ t.left = l ≫ sec j) := by
  intro b A u v x F P
  obtain ⟨a,ha,hs⟩ := descendFiberSections π b Z e U V hV sec hsec A
  obtain ⟨s,l,hsi,hl,hsl⟩ := hs i inf_le_left
  obtain ⟨t,m,htj,hm,htm⟩ := hs j inf_le_right
  have h := hsi.trans htj.symm
  have hz : IsPullback (Spec.map (CommRingCat.ofHom (torusScalar R K J)))
      (schemeTorus K J).hom v b :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (torusScalar_pushout R K J)
  obtain ⟨w,q,hw,hq,changeMap⟩ := descendFiberChange ker b u v _ hz
  obtain ⟨d,hd,he⟩ := changeMap s t h
  refine ⟨s,t,w,q,d.left,h,?_,hw,hq,Over.w d,congrArg (fun f : P ⟶ F => f.left) hd,
    congrArg (fun f : P ⟶ G => f.left) he,⟨l,by rw [hsi,hl],hsl⟩,⟨m,by rw [htj,hm],htm⟩⟩
  rw [← Category.assoc,hsi]
  exact ha

#print axioms descendFiberPair
end Q484.HeightFull
