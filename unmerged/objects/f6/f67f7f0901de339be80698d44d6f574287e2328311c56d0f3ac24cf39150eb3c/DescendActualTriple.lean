import Q484.HeightFull.DescendActualStageProduct
import Q484.HeightFull.DescendTripleGraph
import Q484.HeightFull.DescendPairProjection
import Q484.HeightFull.DescendStageProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem descendActualTriple {K R : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra R K] [IsNoetherianRing R] (i : actionRankIndex K) (f : R →+* actionRankRing i)
    (hf : (actionRankIn i).comp f = algebraMap R K)
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {π : G ⟶ B} [IsMonHom π] {J : Type} [Finite J] {c : schemeTorus K J ⟶ G}
    (ker : IsPullback c (lineBase _) π 1)
    {I : Type} [Finite I] (Y : Over (Spec (.of R))) [IsProper Y.hom] [Smooth Y.hom] :
    let Z := ∏ᶜ fun _ : I => Y
    ∀
    (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    {n : ℕ} (U : Fin n → B.left.Opens) (V : Fin n → Z.left.Opens)
    (hV : ∀ k, (pullback.fst Z.hom (goodOpenSpec R K)) ⁻¹ᵁ V k = e.inv.left ⁻¹ᵁ U k)
    (sec : ∀ k, (U k).toScheme ⟶ G.left) (hsec : ∀ k, sec k ≫ π.left = (U k).ι)
    (lo : actionRankIndex K),
    ∃ (m : actionRankIndex K) (h : i ≤ m), lo ≤ m ∧
      let β := Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f))
      let v := (schemeTorus R J).hom
      let A := fun a b => V b ⊓ V a
      ∃ d : ∀ a b, pullback β (descendStageX Z.hom v (A a b)) ⟶
          pullback β (descendStageX Z.hom v (A a b)),
        (∀ a b, d a b ≫ pullback.fst β _ = pullback.fst β _) ∧
        (∀ a b, d a b ≫ descendStageR β Z.hom v (A a b) = descendStageR β Z.hom v (A a b)) ∧
        (∀ a b, descendEdgeProof c U sec Z e m β (A a b) a b (d a b)) ∧
        ∀ a b k, let H := A a b ⊓ A b k
                 let χ := pullback.fst β (descendStageX Z.hom v H)
                 let r := descendStageR β Z.hom v H
                 let x := descendStageV β Z.hom v H
                 ∃ y z, descendActionGraph β Z.hom v (A a b) (d a b) χ r x y ∧
                   descendActionGraph β Z.hom v (A b k) (d b k) χ r y z ∧
                   descendActionGraph β Z.hom v (A a k) (d a k) χ r x z := by
  intro Z e n U V hV sec hsec lo
  have hflat : Flat Z.hom :=
    goodLineFanProperty (@Flat.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => Y)) (limit.isLimit (Discrete.functor (fun _ : I => Y)))
      (fun _ => by infer_instance)
  obtain ⟨m,h,hlo,hr⟩ := descendActualStageProduct i f hf ker Y e U V hV sec hsec lo
  refine ⟨m,h,hlo,?_⟩
  intro β v A
  have supply (a b : Fin n) :
      ∃ d : pullback β (descendStageX Z.hom v (A a b)) ⟶ pullback β (descendStageX Z.hom v (A a b)),
        d ≫ pullback.fst β _ = pullback.fst β _ ∧
        d ≫ descendStageR β Z.hom v (A a b) = descendStageR β Z.hom v (A a b) ∧
        descendEdgeProof c U sec Z e m β (A a b) a b d := by
    obtain ⟨s,t,w,q,α,p,d,hp,hs,ht,he,⟨k,_,_,_,hk,hd⟩,hst,hu,hw,hq,ha,hw',he',hl,hl'⟩ :=
      hr (b,a)
    refine ⟨d,ht,?_,?_⟩
    · unfold descendStageR
      rw [← Category.assoc (pullback.snd _ _) (pullback.fst _ _),← hk,Category.assoc k,← Category.assoc d,hd]
    · intro W g hg
      apply descendStageEdge π c U sec a b Z e s t w q α ha hw' he' hst hl hl'
        m p d hp he _ _ _ _ W g hg
      · rw [hu,← Category.assoc w.left,hw,Category.assoc (pullback.snd _ _)]
        unfold descendStageR
        rw [← Category.assoc p,hs]
      · unfold descendStageV
        rw [← Category.assoc p,hs,hq]
  choose d hd using supply
  exact ⟨d,fun a b => (hd a b).1,fun a b => (hd a b).2.1,fun a b => (hd a b).2.2,
    fun a b k => descendTripleGraph ker U sec Z e m β V a b k d
      (fun l r => (hd l r).1) (fun l r => (hd l r).2.2)⟩

#print axioms descendActualTriple
end Q484.HeightFull
