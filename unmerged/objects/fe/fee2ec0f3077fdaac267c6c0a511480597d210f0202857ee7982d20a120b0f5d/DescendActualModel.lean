import Q484.HeightFull.DescendActualFiber
import Q484.HeightFull.DescendChartGeometry
import Q484.HeightFull.DescendFiberProjection
import Q484.HeightFull.DescendGlueBase
import Q484.HeightFull.DescendActualAtlas
import Q484.HeightFull.ActionRankOpenCover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

theorem descendActualModel {K R : Type} [Field K] [NumberField K] [CommRing R]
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
    (tail : ∀ (j : actionRankIndex K) (h : i ≤ j) (T : Over (Spec (.of (actionRankRing j))))
      (b : T.left ⟶ Z.left), b ≫ Z.hom =
        T.hom ≫ Spec.map (CommRingCat.ofHom ((actionRankTransition h).comp f)) →
        Surjective (Sigma.desc (fun r => (b ⁻¹ᵁ V r).ι)))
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
        QuasiCompact (proj ≫ u) ∧ LocallyOfFiniteType (proj ≫ u) ∧
        Flat (proj ≫ u) ∧ IsSeparated (proj ≫ u) ∧
        (∃ d : B ≅ (Over.pullback (descendTailBase m)).obj (Over.mk u),
          d.hom.left ≫ pullback.fst u (descendTailBase m) = b ∧
          iso.hom ≫ (Over.pullback (descendTailBase m)).map
            (show Over.mk (proj ≫ u) ⟶ Over.mk u from Over.homMk proj rfl) = π ≫ d.hom) ∧
        b ≫ s = e.hom.left ≫ pullback.fst Z.hom (goodOpenSpec R K) ∧
        iso.hom.left ≫ pullback.fst (proj ≫ u) (descendTailBase m) ≫ proj = π.left ≫ b ∧
        ∀ j, ∃ chart : (descendPatch p patches j).toScheme ⟶ X,
          IsPullback (p ∣_ patches j) chart (patches j).ι proj := by
  intro Z e n U V hV sec hsec cover tail lo
  obtain ⟨m,h,hlo,X,proj,b,iso,hb,bs,hi,charts⟩ :=
    descendActualFiber (I := I) i f hf ker Y e U V hV sec hsec cover lo
  refine ⟨m,h,hlo,?_⟩
  intro β v u s p patches
  have hprop : IsProper Z.hom := actionRankProperPower Y I
  have hsm : Smooth Z.hom :=
    goodLineFanProperty (@Smooth.{0}) (fun _ => by intros; infer_instance)
      (Pi.π (fun _ : I => Y)) (limit.isLimit (Discrete.functor (fun _ : I => Y)))
      (fun _ => by infer_instance)
  have hs := tail m h (Over.mk u) s (pullback.condition.symm)
  obtain ⟨hc,ht,hf,hs'⟩ := descendChartGeometry J u (s ≫ Z.hom) proj patches hs charts
  exact ⟨X,proj,b,iso,hc,ht,hf,hs',descendFiberProjection π _ u b hb proj iso hi,bs,hi,charts⟩

#print axioms descendActualModel
end Q484.HeightFull
