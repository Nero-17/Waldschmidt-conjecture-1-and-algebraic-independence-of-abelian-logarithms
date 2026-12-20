import Q484.HeightFull.DescendActualOpenLaw
import Q484.HeightFull.DescendCoverTail
import Q484.HeightFull.DescendProductProjection
open NumberField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem descendActualAtlas {K R : Type} [Field K] [NumberField K] [CommRing R]
    [Algebra (𝓞 K) R] [Algebra R K] (a : 𝓞 K) (ha : a ≠ 0) [IsLocalization.Away a R]
    (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
    {π : G ⟶ B} [IsMonHom π] {J : Type} [Finite J] {c : schemeTorus K J ⟶ G}
    (ker : IsPullback c (lineBase _) π 1)
    {I : Type} [Finite I] (Y : Over (Spec (.of R))) [IsProper Y.hom] [Smooth Y.hom] :
    let Z := ∏ᶜ fun _ : I => Y
    ∀
    (e : B ≅ (Over.pullback (goodOpenSpec R K)).obj Z)
    {n : ℕ} (U : Fin n → B.left.Opens)
    (cover : Surjective (Sigma.desc (fun i => (U i).ι)))
    (sections : ∀ k, ∃ s : (U k).toScheme ⟶ G.left, s ≫ π.left = (U k).ι)
    (lo : actionRankIndex K),
    ∃ (sec : ∀ k, (U k).toScheme ⟶ G.left) (V : Fin n → Z.left.Opens)
      (i : actionRankIndex K) (f : R →+* actionRankRing i),
      (∀ k, sec k ≫ π.left = (U k).ι) ∧
      (∀ k, (pullback.fst Z.hom (goodOpenSpec R K)) ⁻¹ᵁ V k = e.inv.left ⁻¹ᵁ U k) ∧
      (actionRankIn i).comp f = algebraMap R K ∧
    ∃ (m : actionRankIndex K) (h : i ≤ m), lo ≤ m ∧
      let β := Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f))
      let v := (schemeTorus R J).hom
      let A := fun a b => V b ⊓ V a
      ∃ d : ∀ a b, pullback β (descendStageX Z.hom v (A a b)) ⟶
          pullback β (descendStageX Z.hom v (A a b)),
        (∀ a b, d a b ≫ pullback.fst β _ = pullback.fst β _) ∧
        (∀ a b, d a b ≫ descendStageR β Z.hom v (A a b) = descendStageR β Z.hom v (A a b)) ∧
        (∀ a b, descendEdgeProof c U sec Z e m β (A a b) a b (d a b)) ∧
        let u := pullback.fst β Z.hom
        let s := pullback.snd β Z.hom
        let p := pullback.fst (s ≫ Z.hom) v
        let q := pullback.snd (s ≫ Z.hom) v
        let patches := fun a => s ⁻¹ᵁ V a
        Surjective (Sigma.desc (fun r => (patches r).ι)) ∧
        ∃ (t : ∀ i j, (descendDouble p patches i j).toScheme ⟶ (descendDouble p patches j i).toScheme)
          (overBase : ∀ i j, t i j ≫ (descendDouble p patches j i).ι ≫ p = (descendDouble p patches i j).ι ≫ p)
          (diagonal : ∀ i, t i i = 𝟙 _) (inverse : ∀ i j, t i j ≫ t j i = 𝟙 _)
          (law : ∀ {W : Scheme.{0}} (i j k : Fin n)
            (a : W ⟶ (descendDouble p patches i j).toScheme)
            (b : W ⟶ (descendDouble p patches i k).toScheme)
            (c : W ⟶ (descendDouble p patches j k).toScheme),
            a ≫ (descendDouble p patches i j).ι = b ≫ (descendDouble p patches i k).ι →
            c ≫ (descendDouble p patches j k).ι = a ≫ t i j ≫ (descendDouble p patches j i).ι →
            c ≫ t j k ≫ (descendDouble p patches k j).ι = b ≫ t i k ≫ (descendDouble p patches k i).ι),
          let D := (descendProductAtlas p patches t overBase diagonal inverse law).glue
          (∃ proj : D.glued ⟶ pullback β Z.hom,
            ∀ j : Fin n, IsPullback (p ∣_ patches j) (D.ι j) (patches j).ι proj) ∧
          ∀ {W : Scheme.{0}} (i j : Fin n) (a : W ⟶ (descendDouble p patches i j).toScheme),
            let f := a ≫ (descendDouble p patches i j).ι
            descendActionGraph β Z.hom v (A i j) (d i j) (f ≫ p ≫ u) (f ≫ p ≫ s) (f ≫ q)
              (a ≫ t i j ≫ (descendDouble p patches j i).ι ≫ q) := by
  intro Z e n U cover sections lo
  obtain ⟨noeth,_,_⟩ := actionRankBaseRing a ha R hu
  choose sec hsec using sections
  obtain ⟨V,hV,i,f,hf,tail⟩ := descendCoverTail (I := I) a ha hu Y e U cover
  obtain ⟨m,h,hlo,d,hd,hr,edges,t,overBase,diagonal,inverse,law,graph⟩ :=
    descendActualOpenLaw (I := I) i f hf ker Y e U V hV sec hsec lo
  refine ⟨sec,V,i,f,hsec,hV,hf,m,h,hlo,?_⟩
  intro β v A
  refine ⟨d,hd,hr,edges,?_⟩
  intro u s p q patches
  refine ⟨tail m h (Over.mk u) s pullback.condition.symm,
    t,overBase,diagonal,inverse,law,?_⟩
  intro D
  exact ⟨descendProductProjection p patches t overBase diagonal inverse law,graph⟩

#print axioms descendActualAtlas
end Q484.HeightFull
