import Q484.HeightFull.ActualBostArrowLinearFiber
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E F : VectorExtension A}

theorem actualBostDiffDescend (hd : E.degree = 1) (u z : ActualArrowOver E F L)
    (b : Fin F.degree → L) (hu : actualBostAll u b) (hz : actualBostAll z b)
    {W : Over (Spec (.of K))} (s : W ⟶ Over.mk (fieldSpecMap K L)) (q : W ⟶ A.variety) :
    ∃ d : W ⟶ F.total, d ≫ F.projection = 1 ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ W) (x : T ⟶ E.total), x ≫ E.projection = a ≫ q →
        a ≫ d = (actualBostDiff u z (a ≫ s) (Additive.ofMul x)).toMul := by
  let P := Over.mk (pullback.snd E.projection.left q.left ≫ W.hom)
  let p : P ⟶ W := Over.homMk (pullback.snd _ _) rfl
  let e : P ⟶ E.total := Over.homMk (pullback.fst E.projection.left q.left) (by
    change pullback.fst E.projection.left q.left ≫ E.total.hom = pullback.snd _ _ ≫ W.hom
    rw [← Over.w E.projection,← Category.assoc,pullback.condition,Category.assoc,Over.w])
  have he : e ≫ E.projection = p ≫ q := Over.OverMorphism.ext pullback.condition
  haveI : QuasiCompact E.projection.left := by
    haveI : QuasiCompact (E.projection.left ≫ A.variety.hom) := by rw [Over.w]; infer_instance
    exact QuasiCompact.of_comp E.projection.left A.variety.hom
  haveI : EffectiveEpi p.left := by
    change EffectiveEpi (pullback.snd E.projection.left q.left)
    infer_instance
  let f := (actualBostDiff u z (p ≫ s) (Additive.ofMul e)).toMul
  have hc : ∀ {Y : Scheme.{0}} (a c : Y ⟶ P.left), a ≫ p.left = c ≫ p.left → a ≫ f.left = c ≫ f.left := by
    intro Y a c h
    let T := Over.mk (a ≫ P.hom)
    let i : T ⟶ P := Over.homMk a rfl
    let j : T ⟶ P := Over.homMk c (by
      change c ≫ P.hom = a ≫ P.hom
      rw [← Over.w p,← Category.assoc,← Category.assoc,h])
    have hij : i ≫ p = j ≫ p := Over.OverMorphism.ext h
    have hf : i ≫ f = j ≫ f := by
      unfold f
      rw [actualBostDiffNat,actualBostDiffNat,← Category.assoc,hij,Category.assoc]
      apply congrArg Additive.toMul
      apply actualBostDiffFiber hd u z b hu hz
      rw [Category.assoc,Category.assoc,he,← Category.assoc,hij,Category.assoc]
    exact congrArg (fun m : T ⟶ F.total => m.left) hf
  let g := EffectiveEpi.desc p.left f.left hc
  have hg : p.left ≫ g = f.left := EffectiveEpi.fac _ _ hc
  let d : W ⟶ F.total := Over.homMk g (by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc,hg,Over.w,Over.w])
  have hd' : p ≫ d = f := Over.OverMorphism.ext hg
  refine ⟨d,?_,?_⟩
  · have h := map_sub (F.project P) (Additive.ofMul (u.app (p ≫ s) e)) (Additive.ofMul (z.app (p ≫ s) e))
    change Additive.ofMul (f ≫ F.projection) = Additive.ofMul (u.app (p ≫ s) e ≫ F.projection) -
      Additive.ofMul (z.app (p ≫ s) e ≫ F.projection) at h
    rw [u.proj,z.proj,sub_self] at h
    have hf : p ≫ d ≫ F.projection = p ≫ (1 : W ⟶ A.variety) := by
      rw [← Category.assoc,hd',MonObj.comp_one]
      exact congrArg Additive.toMul h
    apply Over.OverMorphism.ext
    apply (cancel_epi p.left).mp
    exact congrArg (fun m : P ⟶ A.variety => m.left) hf
  · intro T a x hx
    have hh : x.left ≫ E.projection.left = a.left ≫ q.left := congrArg (fun m => m.left) hx
    let i : T ⟶ P := Over.homMk (pullback.lift _ _ hh) (by
      change pullback.lift _ _ hh ≫ pullback.snd _ _ ≫ W.hom = T.hom
      rw [pullback.lift_snd_assoc,Over.w])
    have ip : i ≫ p = a := Over.OverMorphism.ext (pullback.lift_snd _ _ hh)
    have ie : i ≫ e = x := Over.OverMorphism.ext (pullback.lift_fst _ _ hh)
    rw [← ip,Category.assoc,hd']
    unfold f
    rw [actualBostDiffNat,ie,Category.assoc]
end Q484.HeightFull
