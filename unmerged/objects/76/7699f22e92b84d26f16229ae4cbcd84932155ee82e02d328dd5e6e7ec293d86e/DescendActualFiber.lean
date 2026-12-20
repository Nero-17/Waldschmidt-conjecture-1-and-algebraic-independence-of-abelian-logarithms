import Q484.HeightFull.DescendPatchGlobal
import Q484.HeightFull.DescendGlueBase
import Q484.HeightFull.DescendActualAtlas
import Q484.HeightFull.ActionRankOpenCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem descendActualFiber {K R : Type} [Field K] [NumberField K] [CommRing R]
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
    (cover : Surjective (Sigma.desc (fun i => (U i).ι)))
    (lo : actionRankIndex K),
    ∃ (m : actionRankIndex K) (h : i ≤ m), lo ≤ m ∧
      let β := Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f))
      let v := (schemeTorus R J).hom
      let u := pullback.fst β Z.hom
      let s := pullback.snd β Z.hom
      let p := pullback.fst (s ≫ Z.hom) v
      let patches := fun a => s ⁻¹ᵁ V a
      ∃ (X : Scheme.{0}) (proj : X ⟶ pullback β Z.hom) (b : B.left ⟶ pullback β Z.hom)
        (iso : G ≅ (Over.pullback (descendTailBase m)).obj (Over.mk (proj ≫ u))),
        IsPullback b B.hom u (descendTailBase m) ∧
        b ≫ s = e.hom.left ≫ pullback.fst Z.hom (goodOpenSpec R K) ∧
        iso.hom.left ≫ pullback.fst (proj ≫ u) (descendTailBase m) ≫ proj = π.left ≫ b ∧
        ∀ j, ∃ chart : (descendPatch p patches j).toScheme ⟶ X,
          IsPullback (p ∣_ patches j) chart (patches j).ι proj := by
  intro Z e n U V hV sec hsec cover lo
  obtain ⟨m,h,hlo,d,hd,hr,edges,t,overBase,diagonal,inverse,law,graph⟩ :=
    descendActualOpenLaw (I := I) i f hf ker Y e U V hV sec hsec lo
  refine ⟨m,h,hlo,?_⟩
  intro β v u s p patches
  let q := pullback.snd (s ≫ Z.hom) v
  let D := (descendProductAtlas p patches t overBase diagonal inverse law).glue
  obtain ⟨proj,charts⟩ := descendProductProjection p patches t overBase diagonal inverse law
  have hv : descendTailBase m ≫ β = goodOpenSpec R K := by
    change Spec.map (CommRingCat.ofHom (actionRankIn m)) ≫
      Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f)) =
      Spec.map (CommRingCat.ofHom (algebraMap R K))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (actionRankIn_transition_apply h (f x)).trans (DFunLike.congr_fun hf x)
  obtain ⟨b,bu,bs,hb⟩ := descendGlueBase (descendTailBase m) β u (Z := Z) s
    (IsPullback.of_hasPullback _ _) _ hv e
  have hc : ∀ x : B.left, ∃ j, x ∈ U j := by
    intro x
    obtain ⟨j,hj⟩ := (actionRankSigmaCover _).mp cover x
    rw [Scheme.Opens.range_ι] at hj
    exact ⟨j,hj⟩
  obtain ⟨ee,hee⟩ := descendPatchGlobal p patches t overBase diagonal inverse law ker U sec
    Z e m β u s q (IsPullback.of_hasPullback _ _) V rfl hV hsec hc b bu bs
    (fun a b => V b ⊓ V a) d edges graph proj charts
  obtain ⟨iso,hi⟩ := descendGlueBaseIso π (descendTailBase m) u b hb proj ee hee
  exact ⟨D.glued,proj,b,iso,hb,bs,hi,fun j => ⟨D.ι j,charts j⟩⟩

#print axioms descendActualFiber
end Q484.HeightFull
