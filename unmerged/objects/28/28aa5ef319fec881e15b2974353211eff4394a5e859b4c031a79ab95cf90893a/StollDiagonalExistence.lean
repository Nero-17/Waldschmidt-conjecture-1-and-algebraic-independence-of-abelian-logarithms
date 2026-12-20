import Q484.Curve.DiagonalUniformOpen
import Q484.Curve.MapThreshold
import Q484.Curve.StollAffineFraction
import Q484.Curve.TensorNoetherian
import Q484.Curve.DerivationAlgebraic
import Q484.Curve.CurveOpenDimension
import Q484.Geometry.ProjectivePole
import Q484.AddFibre.FromSpec

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

private theorem stollRestrictPair {X Y Z B : Scheme.{0}} (p q : Z ⟶ X) (d : X ⟶ Z)
    (f : X ⟶ B) (sq : IsPullback p q f f) (dp : d ≫ p = 𝟙 _) (dq : d ≫ q = 𝟙 _)
    (j : Y ⟶ X) [IsOpenImmersion j] :
    ∃ (T : Scheme.{0}) (i : T ⟶ Z) (_ : IsOpenImmersion i) (u v : T ⟶ Y) (l : Y ⟶ T),
      IsPullback u v (j ≫ f) (j ≫ f) ∧ l ≫ u = 𝟙 _ ∧ l ≫ v = 𝟙 _ ∧
      i ≫ p = u ≫ j ∧ i ≫ q = v ≫ j ∧ l ≫ i = j ≫ d := by
  let a := pullback.fst p j
  let b := pullback.snd p j
  have h : IsPullback a b p j := IsPullback.of_hasPullback _ _
  have h' : IsPullback b (a ≫ q) (j ≫ f) f := h.flip.paste_vert sq
  let c := pullback.fst (a ≫ q) j
  let e := pullback.snd (a ≫ q) j
  have g : IsPullback c e (a ≫ q) j := IsPullback.of_hasPullback _ _
  have g' : IsPullback (c ≫ b) e (j ≫ f) (j ≫ f) := g.paste_horiz h'
  have ha : (j ≫ d) ≫ p = 𝟙 Y ≫ j := by rw [Category.assoc,dp,Category.comp_id,Category.id_comp]
  let s := h.lift _ _ ha
  have hb : s ≫ a ≫ q = 𝟙 Y ≫ j := by
    rw [← Category.assoc,show s ≫ a = j ≫ d from h.lift_fst _ _ _,Category.assoc,dq,
      Category.comp_id,Category.id_comp]
  let l := g.lift _ _ hb
  have hc : l ≫ c = s := g.lift_fst _ _ _
  have ho : IsOpenImmersion (c ≫ a) := by unfold c a; infer_instance
  exact ⟨_,c ≫ a,ho,_,_,l,g',by rw [← Category.assoc,hc]; exact h.lift_snd _ _ _,
    g.lift_snd _ _ _,by rw [Category.assoc,h.w,Category.assoc],
    (Category.assoc _ _ _).trans g.w,by rw [← Category.assoc,hc]; exact h.lift_fst _ _ _⟩

private theorem stollAppSquare {X Y Z T : Scheme.{0}} (i : T ⟶ Z) [IsOpenImmersion i]
    (j : Y ⟶ X) (p : Z ⟶ X) (u : T ⟶ Y) (ep : i ≫ p = u ≫ j)
    (U : X.Opens) (V : Y.Opens) (W : T.Opens)
    (hj : V ≤ j ⁻¹ᵁ U) (hu : W ≤ u ⁻¹ᵁ V) (hp : i ''ᵁ W ≤ p ⁻¹ᵁ U)
    (t : Γ(X,U)) :
    (i.appIso W).hom (p.appLE U (i ''ᵁ W) hp t) = u.appLE V W hu (j.appLE U V hj t) := by
  rw [i.appIso_hom' W]
  have eq : p.appLE U (i ''ᵁ W) hp ≫ i.appLE (i ''ᵁ W) W (i.preimage_image_eq W).ge =
      j.appLE U V hj ≫ u.appLE V W hu := by
    rw [Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
    have tr (a b : T ⟶ X) (e : a = b) (ha : W ≤ a ⁻¹ᵁ U) (hb : W ≤ b ⁻¹ᵁ U) :
        a.appLE U W ha = b.appLE U W hb := by subst b; rfl
    exact tr _ _ ep _ _
  exact ConcreteCategory.congr_hom eq t

private theorem stollAppRestrict {X : Scheme.{0}} (U : X.Opens) (hU : IsAffineOpen U)
    (V : (Spec Γ(X,U)).Opens) (L : X.Opens) (hL : L ≤ U) (hj : V ≤ hU.fromSpec ⁻¹ᵁ L)
    (t : Γ(X,U)) :
    hU.fromSpec.appLE L V hj (X.presheaf.map (homOfLE hL).op t) = affineConst V t := by
  have htop : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have eq : X.presheaf.map (homOfLE hL).op ≫ hU.fromSpec.appLE L V hj =
      (Scheme.ΓSpecIso Γ(X,U)).inv ≫ Scheme.Hom.appLE (𝟙 (Spec Γ(X,U))) ⊤ V (by simp) := by
    rw [← Q484.AddFibre.fromSpec_appLE_self hU htop]
    have hres : X.presheaf.map (homOfLE hL).op = (𝟙 X : X ⟶ X).appLE U L hL := by
      simp [Scheme.Hom.appLE]
    rw [hres,Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]
    have tr (a b : Spec Γ(X,U) ⟶ X) (e : a = b) (ha : V ≤ a ⁻¹ᵁ U) (hb : V ≤ b ⁻¹ᵁ U) :
        a.appLE U V ha = b.appLE U V hb := by subst b; rfl
    exact tr _ _ (by simp) _ _
  exact ConcreteCategory.congr_hom eq t

private theorem stollKernelTransfer {X Y Z T : Scheme.{0}}
    (i : T ⟶ Z) [IsOpenImmersion i] (j : Y ⟶ X) [IsOpenImmersion j]
    (p q : Z ⟶ X) (u v : T ⟶ Y) (Δ : X ⟶ Z) (l : Y ⟶ T)
    (ep : i ≫ p = u ≫ j) (eq : i ≫ q = v ≫ j) (el : l ≫ i = j ≫ Δ)
    (V : Y.Opens) (W : T.Opens)
    (hu : W ≤ u ⁻¹ᵁ V) (hv : W ≤ v ⁻¹ᵁ V) (hl : V ≤ l ⁻¹ᵁ W)
    (t : Γ(X,j ''ᵁ V)) (a : Γ(Y,V))
    (ha : j.appLE (j ''ᵁ V) V (j.preimage_image_eq V).ge t = a)
    (hk : RingHom.ker (l.appLE W V hl).hom ≤
      Ideal.span {u.appLE V W hu a - v.appLE V W hv a}) :
    ∃ (hp : i ''ᵁ W ≤ p ⁻¹ᵁ (j ''ᵁ V)) (hq : i ''ᵁ W ≤ q ⁻¹ᵁ (j ''ᵁ V))
      (hd : j ''ᵁ V ≤ Δ ⁻¹ᵁ (i ''ᵁ W)),
      RingHom.ker (Δ.appLE (i ''ᵁ W) (j ''ᵁ V) hd).hom ≤
      Ideal.span {p.appLE _ _ hp t - q.appLE _ _ hq t} := by
  have hp : i ''ᵁ W ≤ p ⁻¹ᵁ (j ''ᵁ V) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨u z,hu hz,congrArg (fun g : T ⟶ X => g z) ep.symm⟩
  have hq : i ''ᵁ W ≤ q ⁻¹ᵁ (j ''ᵁ V) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨v z,hv hz,congrArg (fun g : T ⟶ X => g z) eq.symm⟩
  have hd : j ''ᵁ V ≤ Δ ⁻¹ᵁ (i ''ᵁ W) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨l z,hl hz,congrArg (fun g : Y ⟶ Z => g z) el⟩
  refine ⟨hp,hq,hd,?_⟩
  intro b hb
  have hz : (i.appIso W).hom b ∈ RingHom.ker (l.appLE W V hl).hom := by
    have e := stollAppSquare j i Δ l el.symm (i ''ᵁ W) W V (i.preimage_image_eq W).ge hl hd b
    rw [← i.appIso_hom' W,show Δ.appLE _ _ hd b = 0 from hb,map_zero] at e
    exact e.symm
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hk hz)
  refine Ideal.mem_span_singleton.mpr ⟨(i.appIso W).inv c,?_⟩
  apply_fun (i.appIso W).hom
  · rw [map_mul,map_sub,stollAppSquare i j p u ep _ _ _ (j.preimage_image_eq V).ge hu hp,
      stollAppSquare i j q v eq _ _ _ (j.preimage_image_eq V).ge hv hq,ha]
    simpa using hc
  · exact ConcreteCategory.injective_of_mono _

variable {k : Type} [Field k]

private theorem stollGlobalPair (X : Over (Spec (.of k))) (A : AbelianVariety k)
    (f : X ⟶ A.variety) :
    ∃ (Z : Scheme.{0}) (π₁ π₂ : Z ⟶ X.left) (diff : Z ⟶ A.variety.left)
      (Δ : X.left ⟶ Z), IsPullback π₁ π₂ X.hom X.hom ∧
      Δ ≫ π₁ = 𝟙 _ ∧ Δ ≫ π₂ = 𝟙 _ ∧ Δ ≫ diff = X.hom ≫ A.origin.left ∧
      (∀ (T : Over (Spec (.of k))) (u v : T ⟶ X) (q : T.left ⟶ Z),
        q ≫ π₁ = u.left → q ≫ π₂ = v.left →
        q ≫ diff = ((u ≫ f) * (v ≫ f)⁻¹).left) := by
  let P := pullback X.hom X.hom
  let π₁ : P ⟶ X.left := pullback.fst _ _
  let π₂ : P ⟶ X.left := pullback.snd _ _
  let Z := Over.mk (π₁ ≫ X.hom)
  let a : Z ⟶ X := Over.homMk π₁ rfl
  let b : Z ⟶ X := Over.homMk π₂ pullback.condition.symm
  let diff := (a ≫ f) * (b ≫ f)⁻¹
  let Δ := pullback.lift (𝟙 X.left) (𝟙 X.left) (rfl : 𝟙 X.left ≫ X.hom = 𝟙 X.left ≫ X.hom)
  have d₁ : Δ ≫ π₁ = 𝟙 _ := pullback.lift_fst _ _ _
  have d₂ : Δ ≫ π₂ = 𝟙 _ := pullback.lift_snd _ _ _
  refine ⟨P,π₁,π₂,diff.left,Δ,IsPullback.of_hasPullback _ _,d₁,d₂,?_,?_⟩
  · let q : X ⟶ Z := Over.homMk Δ
      (by change Δ ≫ π₁ ≫ X.hom = _; rw [← Category.assoc,d₁,Category.id_comp])
    let t : X ⟶ fieldSource k := Over.homMk X.hom (Category.comp_id _)
    have ha : q ≫ a = 𝟙 X := Over.OverMorphism.ext d₁
    have hb : q ≫ b = 𝟙 X := Over.OverMorphism.ext d₂
    have hh : q ≫ diff = t ≫ A.origin := by
      change q ≫ ((a ≫ f) * (b ≫ f)⁻¹) = t ≫ (1 : fieldSource k ⟶ A.variety)
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,ha,hb,
        mul_inv_cancel,MonObj.comp_one]
    exact congrArg (fun u : X ⟶ A.variety => u.left) hh

  · intro T u v q hq₁ hq₂
    let l : T ⟶ Z := Over.homMk q
      (by change q ≫ π₁ ≫ X.hom = _; rw [← Category.assoc,hq₁]; exact Over.w u)
    have ha : l ≫ a = u := Over.OverMorphism.ext hq₁
    have hb : l ≫ b = v := Over.OverMorphism.ext hq₂
    have ht : l ≫ diff = (u ≫ f) * (v ≫ f)⁻¹ := by
      unfold diff
      rw [MonObj.comp_mul,GrpObj.comp_inv,← Category.assoc,← Category.assoc,ha,hb]
    exact congrArg (fun t : T ⟶ A.variety => t.left) ht

end Q484.Curve
