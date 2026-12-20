import Q484.HeightFull.ActualBostArrowLinearDescend
import Q484.HeightFull.ActualBostTransferNonSplit
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} {E : VectorExtension A}

theorem actualBostZeroFiberN7 (hd : E.degree = 1) (u : ActualArrowOver E E L)
    (hu : actualBostAll u 0)
    {T : Over (Spec (.of K))} (s : T ⟶ Over.mk (fieldSpecMap K L))
    (x y : T ⟶ E.total) (h : x ≫ E.projection = y ≫ E.projection) :
    u.app s x = u.app s y := by
  have hk : Additive.ofMul x - Additive.ofMul y ∈ (E.project T).ker := by
    rw [AddMonoidHom.mem_ker,map_sub]
    change Additive.ofMul (x ≫ E.projection) - Additive.ofMul (y ≫ E.projection) = 0
    rw [h,sub_self]
  rw [E.project_kernel] at hk
  obtain ⟨v,hv⟩ := hk
  let i : Fin E.degree := ⟨0,by omega⟩
  have hi : v = fun _ => v i := by
    funext j
    exact congrArg v (Fin.ext (by omega))
  have hx : x = (E.kernel T v).toMul * y :=
    congrArg Additive.toMul (eq_add_of_sub_eq hv.symm)
  have hz : (fun j : Fin E.degree =>
      v i * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv ((0 : Fin E.degree → L) j))) = 0 := by
    funext j
    simp
  have he := hu T s (v i)
  rw [hz,map_zero,← hi] at he
  have ho : u.app s (E.kernel T v).toMul = 1 := congrArg Additive.toMul he.symm
  rw [hx,u.mul,ho,one_mul]

theorem actualBostZeroArrowN7 (hd : E.degree = 1) (u : ActualArrowOver E E L)
    (hu : actualBostAll u 0) : actualBostSection E L := by
  let W := actualArrowTest L A.variety
  let s := actualArrowSecond L A.variety
  let q := actualArrowFirst L A.variety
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
  let f := u.app (p ≫ s) e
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
      rw [u.natural,u.natural,← Category.assoc,hij,Category.assoc]
      apply actualBostZeroFiberN7 hd u hu
      rw [Category.assoc,Category.assoc,he,← Category.assoc,hij,Category.assoc]
    exact congrArg (fun m : T ⟶ E.total => m.left) hf
  let g := EffectiveEpi.desc p.left f.left hc
  have hg : p.left ≫ g = f.left := EffectiveEpi.fac _ _ hc
  let d : W ⟶ E.total := Over.homMk g (by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc,hg,Over.w,Over.w])
  have hd' : p ≫ d = f := Over.OverMorphism.ext hg
  refine ⟨d,?_⟩
  have hp : p ≫ d ≫ E.projection = p ≫ q := by
    rw [← Category.assoc,hd']
    exact (u.proj (p ≫ s) e).trans he
  apply Over.OverMorphism.ext
  apply (cancel_epi p.left).mp
  exact congrArg (fun m : P ⟶ A.variety => m.left) hp

#print axioms actualBostZeroArrowN7
end Q484.HeightFull
