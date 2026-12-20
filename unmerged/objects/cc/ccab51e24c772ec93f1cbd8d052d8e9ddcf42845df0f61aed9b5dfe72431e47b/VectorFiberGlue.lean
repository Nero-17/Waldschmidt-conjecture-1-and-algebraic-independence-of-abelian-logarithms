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

private theorem fiberAssoc {H : Type*} [AddCommGroup H] (x y z : H) :
    x + z = y + (z + (x - y)) := by abel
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
    Over.OverMorphism.ext (Scheme.homOfLE_ι _ inf_le_left)
  have hk : k ≫ openArrow E.total Q = openArrow E.total (P ⊓ Q) :=
    Over.OverMorphism.ext (Scheme.homOfLE_ι _ inf_le_right)
  obtain ⟨c,hc⟩ := coverLift E.projection (U ⊓ V)
  have ej : c ≫ vectorOpenLE A inf_le_left = j ≫ a := by
    apply Over.OverMorphism.ext
    apply (cancel_mono U.ι).mp
    have hle : vectorOpenLE A (inf_le_left (a := U) (b := V)) ≫ openArrow A.variety U =
        openArrow A.variety (U ⊓ V) := Over.OverMorphism.ext (Scheme.homOfLE_ι _ inf_le_left)
    exact congrArg (fun z => z.left) (show (c ≫ vectorOpenLE A inf_le_left) ≫ openArrow A.variety U =
      (j ≫ a) ≫ openArrow A.variety U by rw [Category.assoc,hle,hc,Category.assoc,ha,← Category.assoc j,hj]; rfl)
  have ek : c ≫ vectorOpenLE A inf_le_right = k ≫ b := by
    apply Over.OverMorphism.ext
    apply (cancel_mono V.ι).mp
    have hle : vectorOpenLE A (inf_le_right (a := U) (b := V)) ≫ openArrow A.variety V =
        openArrow A.variety (U ⊓ V) := Over.OverMorphism.ext (Scheme.homOfLE_ι _ inf_le_right)
    exact congrArg (fun z => z.left) (show (c ≫ vectorOpenLE A inf_le_right) ≫ openArrow A.variety V =
      (k ≫ b) ≫ openArrow A.variety V by rw [Category.assoc,hle,hc,Category.assoc,hb,← Category.assoc k,hk]; rfl)
  have agree : j ≫ F = k ≫ G := by
    obtain ⟨v,hv,ev⟩ := mF j
    obtain ⟨w,hw,ew⟩ := mG k
    let δ : Fin E.degree → Γ(W.left,⊤) := fun i => c.left.appTop (D i)
    have e : restrictPoints E.total (j ≫ a) t - restrictPoints E.total (k ≫ b) r =
        E.kernel W δ := by
      rw [← ej,← ek,show E.kernel W δ = _ from (E.natural c D).symm,]
      have hh := congrArg (restrictPoints E.total c) hD
      rw [map_sub] at hh
      refine Eq.trans ?_ hh
      change Additive.ofMul ((_ ≫ _) ≫ t.toMul) - Additive.ofMul ((_ ≫ _) ≫ r.toMul) =
        Additive.ofMul (_ ≫ _ ≫ t.toMul) - Additive.ofMul (_ ≫ _ ≫ r.toMul)
      rw [Category.assoc,Category.assoc]; rfl
    have fix : L W δ = δ := by
      refine (nat c D).trans ?_
      exact congrArg (fun d : Fin E.degree → Γ((vectorOpen A (U ⊓ V)).left,⊤) =>
        fun i => c.left.appTop (d i)) hfixed
    have vd : w = v + δ := by
      apply E.faithful W
      rw [map_add,hv,hw,← e,hj,hk]
      exact (sub_add_sub_cancel _ _ _).symm
    apply Additive.ofMul.injective
    rw [ev,ew,vd,map_add,fix,map_add,← e]
    exact fiberAssoc (restrictPoints E.total (j ≫ a) t) (restrictPoints E.total (k ≫ b) r) (E.kernel W (L W v))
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
  have localEq (R : A.variety.left.Opens) (s : schemePoints E.total (vectorOpen A R))
      (d : openSource E.total (E.projection.left ⁻¹ᵁ R) ⟶ openSource A.variety R)
      (hd : d ≫ openArrow A.variety R = openArrow E.total (E.projection.left ⁻¹ᵁ R) ≫ E.projection)
      (N : openSource E.total (E.projection.left ⁻¹ᵁ R) ⟶ E.total)
      (mn : openArrow E.total (E.projection.left ⁻¹ᵁ R) ≫ m = N)
      (act : ∀ {B : Over (Spec (.of K))} (q : B ⟶ openSource E.total (E.projection.left ⁻¹ᵁ R)),
        ∃ u, E.kernel B u = Additive.ofMul (q ≫ openArrow E.total (E.projection.left ⁻¹ᵁ R)) -
          restrictPoints E.total (q ≫ d) s ∧
          Additive.ofMul (q ≫ N) = restrictPoints E.total (q ≫ d) s + E.kernel B (L B u)) :
      let i := openArrow T ((x.toMul ≫ E.projection).left ⁻¹ᵁ R)
      restrictPoints E.total i (Additive.ofMul (x.toMul ≫ m) - Additive.ofMul (y.toMul ≫ m)) =
        restrictPoints E.total i (E.kernel T (L T v)) := by
    intro i
    obtain ⟨p,hp⟩ := coverLift x.toMul (E.projection.left ⁻¹ᵁ R)
    obtain ⟨q,hq⟩ := Fiber.lift (i ≫ y.toMul) (E.projection.left ⁻¹ᵁ R) (by
      intro z
      change ((i ≫ y.toMul) ≫ E.projection).left z ∈ R
      rw [Category.assoc,← eq]
      exact z.property)
    have ep : p ≫ d = q ≫ d := by
      apply Over.OverMorphism.ext
      apply (cancel_mono R.ι).mp
      exact congrArg (fun z => z.left) (show (p ≫ d) ≫ openArrow A.variety R =
        (q ≫ d) ≫ openArrow A.variety R by
          rw [Category.assoc,hd,← Category.assoc,hp,Category.assoc,
            Category.assoc q,hd,← Category.assoc q,hq,Category.assoc]
          exact congrArg (fun z => i ≫ z) eq)
    let B := openSource T ((x.toMul ≫ E.projection).left ⁻¹ᵁ R)
    obtain ⟨u,hu,eu⟩ := act (B := B) p
    obtain ⟨w,hw,ew⟩ := act (B := B) q
    have uv : u - w = fun j => i.left.appTop (v j) := by
      apply E.faithful B
      rw [map_sub,hu,hw,ep,hp,hq,sub_sub_sub_cancel_right,← E.natural i v,hv,map_sub]
      rfl
    rw [map_sub,E.natural,← nat i v,← uv,map_sub,map_sub]
    change Additive.ofMul (i ≫ x.toMul ≫ m) - Additive.ofMul (i ≫ y.toMul ≫ m) = _
    rw [← Category.assoc,← Category.assoc i y.toMul,← hq]
    have ep' : p ≫ openArrow E.total (E.projection.left ⁻¹ᵁ R) = i ≫ x.toMul := hp
    rw [← ep',Category.assoc,Category.assoc q,mn,eu,ew,ep,add_sub_add_left_eq_sub]
  have hcov : (x.toMul ≫ E.projection).left ⁻¹ᵁ U ⊔ (x.toMul ≫ E.projection).left ⁻¹ᵁ V = ⊤ := by
    change (x.toMul ≫ E.projection).left ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [cover]; rfl
  apply Additive.toMul.injective
  exact Fiber.ext _ _ hcov _ _ (congrArg Additive.toMul (localEq U t a ha F mp mF))
    (congrArg Additive.toMul (localEq V r b hb G mq mG))

#print axioms vectorFiberGlue
end Q484.HeightFull
