import Q484.HeightFull.DescendPairStage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem descendActualPairStage {K R : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra R K] [IsNoetherianRing R] (i : actionRankIndex K) (f : R →+* actionRankRing i)
    (hf : (actionRankIn i).comp f = algebraMap R K)
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {π : G ⟶ B} [IsMonHom π] {J : Type} [Finite J] {c : schemeTorus K J ⟶ G}
    (ker : IsPullback c (lineBase _) π 1)
    (Z : Over (Spec (.of R))) [IsProper Z.hom]
    (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    {n : ℕ} (U : Fin n → B.left.Opens) (V : Fin n → Z.left.Opens)
    (hV : ∀ k, (pullback.fst Z.hom (goodOpenSpec R K)) ⁻¹ᵁ V k = e.inv.left ⁻¹ᵁ U k)
    (sec : ∀ k, (U k).toScheme ⟶ G.left) (hsec : ∀ k, sec k ≫ π.left = (U k).ι)
    (lo : actionRankIndex K) :
    ∃ (j : actionRankIndex K) (h : i ≤ j), lo ≤ j ∧ ∀ r : Fin n × Fin n,
      let β := Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f))
      let b := goodOpenSpec R K
      let A := V r.1 ⊓ V r.2
      let u := A.ι ≫ Z.hom
      let v := (schemeTorus R J).hom
      let x := pullback.fst u v ≫ u
      let F := Over.mk (pullback.fst b u)
      let P := Over.mk (pullback.fst b x)
      ∃ (s t : F ⟶ G) (w : P ⟶ F) (q : P ⟶ schemeTorus K J)
        (a : pullback b x ⟶ pullback b x)
        (p : pullback b x ⟶ pullback β x) (d : pullback β x ⟶ pullback β x),
        IsPullback p (pullback.fst b x) (pullback.fst β x) (descendTailBase j) ∧
        p ≫ pullback.snd β x = pullback.snd b x ∧
        d ≫ pullback.fst β x = pullback.fst β x ∧ p ≫ d = a ≫ p ∧
        s ≫ π = t ≫ π ∧
        (s ≫ π ≫ e.hom).left ≫ pullback.fst Z.hom b = pullback.snd b u ≫ A.ι ∧
        w.left ≫ pullback.snd b u = pullback.snd b x ≫ pullback.fst u v ∧
        q.left ≫ Spec.map (CommRingCat.ofHom (torusScalar R K J)) =
          pullback.snd b x ≫ pullback.snd u v ∧
        a ≫ pullback.fst b x = pullback.fst b x ∧
        a ≫ w.left = w.left ∧
        a ≫ ((w ≫ s) * (q ≫ c)).left = ((w ≫ t) * (q ≫ c)).left ∧
        (∃ l : F.left ⟶ (U r.1).toScheme, l ≫ (U r.1).ι = (s ≫ π).left ∧ s.left = l ≫ sec r.1) ∧
        (∃ l : F.left ⟶ (U r.2).toScheme, l ≫ (U r.2).ι = (t ≫ π).left ∧ t.left = l ≫ sec r.2) := by
  have pairs := fun r : Fin n × Fin n => descendFiberPair ker Z e U V hV sec hsec r.1 r.2
  choose s t w q a ha using pairs
  obtain ⟨j,h,hlo,hd⟩ := descendPairStage i f hf J Z V lo a (fun r => (ha r).2.2.2.2.1)
  refine ⟨j,h,hlo,?_⟩
  intro r
  obtain ⟨p,d,hp,hs,ht,he⟩ := hd r
  exact ⟨s r,t r,w r,q r,a r,p,d,hp,hs,ht,he,ha r⟩

#print axioms descendActualPairStage
end Q484.HeightFull
