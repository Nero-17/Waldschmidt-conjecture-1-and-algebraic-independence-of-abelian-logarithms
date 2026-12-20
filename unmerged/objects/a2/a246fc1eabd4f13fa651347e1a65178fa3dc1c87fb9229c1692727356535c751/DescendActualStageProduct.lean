import Q484.HeightFull.DescendActualPairStage
import Q484.HeightFull.DescendPairProjection
import Q484.HeightFull.DescendStageProduct
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem descendActualStageProduct {K R : Type} [Field K] [NumberField K] [CommRing R]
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
        (∃ (k : pullback β x ⟶ pullback β u) (q' : pullback β x ⟶ (schemeTorus (actionRankRing j) J).left),
          IsPullback k q' (pullback.fst β u) (schemeTorus (actionRankRing j) J).hom ∧
          k ≫ pullback.fst β u = pullback.fst β x ∧
          k ≫ pullback.snd β u = pullback.snd β x ≫ pullback.fst u v ∧ d ≫ k = k) ∧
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
  intro Z e n U V hV sec hsec lo
  have hprop : IsProper Z.hom := actionRankProperPower Y I
  have hflat : Flat Z.hom :=
    goodLineFanProperty (@Flat.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => Y)) (limit.isLimit (Discrete.functor (fun _ : I => Y)))
      (fun _ => by infer_instance)
  obtain ⟨j,h,hlo,hr⟩ := descendActualPairStage i f hf ker Z e U V hV sec hsec lo
  refine ⟨j,h,hlo,?_⟩
  intro r β b A u v x F P
  obtain ⟨s,t,w,q,a,p,d,hp,hs,ht,he,rest⟩ := hr r
  have hproj := descendPairProjection j β J Z A p d a w.left hp hs ht he
    rest.2.2.1 rest.2.2.2.2.2.1
  obtain ⟨k,q',hk,h1,h2,h3⟩ := descendStageProduct ((actionRankTransition h).comp f) J u
  exact ⟨s,t,w,q,a,p,d,hp,hs,ht,he,⟨k,q',hk,h1,h2,h3 d ht hproj⟩,rest⟩

#print axioms descendActualStageProduct
end Q484.HeightFull
