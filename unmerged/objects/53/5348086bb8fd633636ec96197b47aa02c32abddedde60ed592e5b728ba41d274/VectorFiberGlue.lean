import Q484.HeightFull.VectorFiberLocal
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    (L : ∀ T : Over (Spec (.of K)), (Fin E.degree → Γ(T.left,⊤)) →+ (Fin E.degree → Γ(T.left,⊤)))
    (nat : ∀ {T S : Over (Spec (.of K))} (f : S ⟶ T) (v : Fin E.degree → Γ(T.left,⊤)),
      L S (fun i => f.left.appTop (v i)) = fun i => f.left.appTop (L T v i))

open Fiber
variable (U V : A.variety.left.Opens) (cover : U ⊔ V = ⊤)
    (t : schemePoints E.total (vectorOpen A U)) (r : schemePoints E.total (vectorOpen A V))
    (ht : t.toMul ≫ E.projection = vectorOpenMap A U)
    (hr : r.toMul ≫ E.projection = vectorOpenMap A V)
    (D : Fin E.degree → Γ((vectorOpen A (U ⊓ V)).left,⊤))
    (hD : restrictPoints E.total (vectorOpenLE A inf_le_left) t -
      restrictPoints E.total (vectorOpenLE A inf_le_right) r = E.kernel (vectorOpen A (U ⊓ V)) D)
    (hfixed : L _ D = D)
include nat cover ht hr hD hfixed in
theorem vectorFiberGlue :
    ∃ f : E.total ⟶ E.total, f ≫ E.projection = E.projection ∧
      ∀ T (x y : schemePoints E.total T) v, E.kernel T v = x - y →
      Additive.ofMul (x.toMul ≫ f) - Additive.ofMul (y.toMul ≫ f) = E.kernel T (L T v) := by
  let P := E.projection.left ⁻¹ᵁ U
  let Q := E.projection.left ⁻¹ᵁ V
  have cov : P ⊔ Q = ⊤ := by
    change E.projection.left ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [cover]; rfl
  obtain ⟨a,ha⟩ := coverLift E.projection U
  obtain ⟨b,hb⟩ := coverLift E.projection V
  obtain ⟨F,hF,mF⟩ := localMap E L nat _ t ht a _ ha.symm
  obtain ⟨G,hG,mG⟩ := localMap E L nat _ r hr b _ hb.symm
  let W := openSource E.total (P ⊓ Q)
  let j : W ⟶ openSource E.total P :=
    Over.homMk (E.total.left.homOfLE inf_le_left) (by
      change _ ≫ P.ι ≫ E.total.hom = (P ⊓ Q).ι ≫ E.total.hom
      rw [← Category.assoc,Scheme.homOfLE_ι])
  let k : W ⟶ openSource E.total Q :=
    Over.homMk (E.total.left.homOfLE inf_le_right) (by
      change _ ≫ Q.ι ≫ E.total.hom = (P ⊓ Q).ι ≫ E.total.hom
      rw [← Category.assoc,Scheme.homOfLE_ι])
  have hj : j ≫ openArrow E.total P = openArrow E.total (P ⊓ Q) :=
    Over.OverMorphism.ext (Scheme.homOfLE_ι _ _)
  have hk : k ≫ openArrow E.total Q = openArrow E.total (P ⊓ Q) :=
    Over.OverMorphism.ext (Scheme.homOfLE_ι _ _)
  obtain ⟨c,hc⟩ := coverLift E.projection (U ⊓ V)
  have ej : c ≫ vectorOpenLE A inf_le_left = j ≫ a := by
    apply Over.OverMorphism.ext
    apply (cancel_mono U.ι).mp
    have hle : vectorOpenLE A (inf_le_left (a := U) (b := V)) ≫ openArrow A.variety U =
        openArrow A.variety (U ⊓ V) := Over.OverMorphism.ext (Scheme.homOfLE_ι _ _)
    exact congrArg (fun z => z.left) (show (c ≫ vectorOpenLE A inf_le_left) ≫ openArrow A.variety U =
      (j ≫ a) ≫ openArrow A.variety U by rw [Category.assoc,hle,hc,Category.assoc,ha,← Category.assoc,hj])
  have ek : c ≫ vectorOpenLE A inf_le_right = k ≫ b := by
    apply Over.OverMorphism.ext
    apply (cancel_mono V.ι).mp
    have hle : vectorOpenLE A (inf_le_right (a := U) (b := V)) ≫ openArrow A.variety V =
        openArrow A.variety (U ⊓ V) := Over.OverMorphism.ext (Scheme.homOfLE_ι _ _)
    exact congrArg (fun z => z.left) (show (c ≫ vectorOpenLE A inf_le_right) ≫ openArrow A.variety V =
      (k ≫ b) ≫ openArrow A.variety V by rw [Category.assoc,hle,hc,Category.assoc,hb,← Category.assoc,hk])
  have agree : j ≫ F = k ≫ G := by
    obtain ⟨v,hv,ev⟩ := mF j
    obtain ⟨w,hw,ew⟩ := mG k
    let δ := fun i => c.left.appTop (D i)
    have e : restrictPoints E.total (j ≫ a) t - restrictPoints E.total (k ≫ b) r =
        E.kernel W δ := by
      rw [← ej,← ek,show E.kernel W δ = _ from (E.natural c D).symm,← hD,map_sub]
      change Additive.ofMul ((_ ≫ _) ≫ t.toMul) - Additive.ofMul ((_ ≫ _) ≫ r.toMul) =
        Additive.ofMul (_ ≫ _ ≫ t.toMul) - Additive.ofMul (_ ≫ _ ≫ r.toMul)
      rw [Category.assoc,Category.assoc]
    have fix : L W δ = δ := by unfold δ; rw [nat c D,hfixed]
    have vd : w = v + δ := by
      apply E.faithful W
      rw [map_add,hv,hw,← e,hj,hk]
      abel
    apply Additive.ofMul.injective
    rw [ev,ew,vd,map_add,fix,map_add,← e]
    abel
  obtain ⟨f,⟨fp,fq⟩,_⟩ := Q484.Crystal.twoOpenGlue P Q cov F.left G.left
    (congrArg (fun z => z.left) agree)
  have hf : f ≫ E.total.hom = E.total.hom := by
    have e := Q484.Crystal.twoOpenGlue P Q cov (P.ι ≫ E.total.hom) (Q.ι ≫ E.total.hom)
      (by rw [← Category.assoc,← Category.assoc,Scheme.homOfLE_ι,Scheme.homOfLE_ι])
    refine e.unique ?_ ⟨rfl,rfl⟩
    constructor
    · rw [← Category.assoc,fp]; exact Over.w F
    · rw [← Category.assoc,fq]; exact Over.w G
  let m : E.total ⟶ E.total := Over.homMk f hf
  have mp : openArrow E.total P ≫ m = F := Over.OverMorphism.ext fp
  have mq : openArrow E.total Q ≫ m = G := Over.OverMorphism.ext fq
  refine ⟨m,Fiber.ext P Q cov _ _ ?_ ?_,?_⟩
  · rw [← Category.assoc,mp,hF]
  · rw [← Category.assoc,mq,hG]
  intro T x y v hv
  have eq : x.toMul ≫ E.projection = y.toMul ≫ E.projection := by
    apply Additive.ofMul.injective
    change E.project T x = E.project T y
    rw [← sub_eq_zero,← map_sub,← hv]
    exact (E.exactness _ _).mpr ⟨_,rfl⟩
  trace_state
end Q484.HeightFull
