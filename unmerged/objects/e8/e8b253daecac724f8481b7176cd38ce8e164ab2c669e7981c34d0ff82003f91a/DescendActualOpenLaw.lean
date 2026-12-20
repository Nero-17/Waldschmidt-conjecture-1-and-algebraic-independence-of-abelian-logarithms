import Q484.HeightFull.DescendActualTriple
import Q484.HeightFull.DescendOpenLaw
import Q484.HeightFull.DescendEdgeIdentity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem descendActualOpenLaw {K R : Type} [Field K] [NumberField K] [CommRing R]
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
        let u := pullback.fst β Z.hom
        let s := pullback.snd β Z.hom
        let p := pullback.fst (s ≫ Z.hom) v
        let q := pullback.snd (s ≫ Z.hom) v
        let patches := fun a => s ⁻¹ᵁ V a
        ∃ t : ∀ i j, (descendDouble p patches i j).toScheme ⟶ (descendDouble p patches j i).toScheme,
          (∀ i j, t i j ≫ (descendDouble p patches j i).ι ≫ p = (descendDouble p patches i j).ι ≫ p) ∧
          (∀ i, t i i = 𝟙 _) ∧ (∀ i j, t i j ≫ t j i = 𝟙 _) ∧
          (∀ {W : Scheme.{0}} (i j k : Fin n)
            (a : W ⟶ (descendDouble p patches i j).toScheme)
            (b : W ⟶ (descendDouble p patches i k).toScheme)
            (c : W ⟶ (descendDouble p patches j k).toScheme),
            a ≫ (descendDouble p patches i j).ι = b ≫ (descendDouble p patches i k).ι →
            c ≫ (descendDouble p patches j k).ι = a ≫ t i j ≫ (descendDouble p patches j i).ι →
            c ≫ t j k ≫ (descendDouble p patches k j).ι = b ≫ t i k ≫ (descendDouble p patches k i).ι) ∧
          ∀ {W : Scheme.{0}} (i j : Fin n) (a : W ⟶ (descendDouble p patches i j).toScheme),
            let f := a ≫ (descendDouble p patches i j).ι
            descendActionGraph β Z.hom v (A i j) (d i j) (f ≫ p ≫ u) (f ≫ p ≫ s) (f ≫ q)
              (a ≫ t i j ≫ (descendDouble p patches j i).ι ≫ q) := by
  intro Z e n U V hV sec hsec lo
  have hflat : Flat Z.hom :=
    goodLineFanProperty (@Flat.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => Y)) (limit.isLimit (Discrete.functor (fun _ : I => Y)))
      (fun _ => by infer_instance)
  obtain ⟨m,h,hlo,d,hd,hr,edges,triangle⟩ := descendActualTriple i f hf ker Y e U V hV sec hsec lo
  refine ⟨m,h,hlo,?_⟩
  intro β v A
  refine ⟨d,hd,hr,edges,?_⟩
  intro u s p q patches
  exact descendOpenLaw β Z.hom v u s p q V pullback.condition.symm
    (IsPullback.of_hasPullback _ _) d hd
    (fun a => descendEdgeIdentity ker U sec Z e m β (A a a) a (d a a) (hd a a) (edges a a))
    triangle

#print axioms descendActualOpenLaw
end Q484.HeightFull
