import JMapSevenN6SectionRatioSystem
import Q484.Projection.VeroneseExt
import Q484.Projection.RatioOpen

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096

variable {K I : Type} [Field K] {T : Scheme.{0}}

private theorem n6ChartRecover {A : CommRingCat.{0}} (p : A ⟶ Γ(T,⊤)) :
    (Scheme.ΓSpecIso A).inv ≫ (T.toSpecΓ ≫ Spec.map p).appTop = p := by
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

private theorem n6ChartRead (j : I) (p : Γ(space I K,U K j) ⟶ Γ(T,⊤))
    (m : T ⟶ space I K) (hm : m ⁻¹ᵁ U K j = ⊤)
    (h : T.toSpecΓ ≫ Spec.map p ≫ (affine_U K j).isoSpec.inv ≫ (U K j).ι = m) :
    m.appLE (U K j) ⊤ hm.ge = p := by
  have e : T.toSpecΓ ≫ Spec.map (m.appLE (U K j) ⊤ hm.ge) =
      T.toSpecΓ ≫ Spec.map p := by
    apply (cancel_mono (affine_U K j).fromSpec).mp
    rw [Category.assoc, Category.assoc]
    exact (pull_factor m j hm).trans h.symm
  rw [← n6ChartRecover (m.appLE (U K j) ⊤ hm.ge), e, n6ChartRecover]

private theorem n6ChartOfValues (β : T ⟶ Spec (.of K)) (j : I)
    (R : I → Γ(T,⊤)) (hj : R j = 1) :
    ∃ f : T ⟶ (U K j).toScheme,
      let m := f ≫ (U K j).ι
      m ≫ projection I K = β ∧
      (∀ (S : Scheme.{0}) (u : S ⟶ T), ∃ hu : (u ≫ m) ⁻¹ᵁ U K j = ⊤,
        ∀ k, coord (u ≫ m) j hu k = u.appTop (R k)) ∧
      ∀ k, m ⁻¹ᵁ U K k = T.basicOpen (R k) := by
  let b : CommRingCat.of K ⟶ Γ(T,⊤) := (Scheme.ΓSpecIso (.of K)).inv ≫ β.appTop
  let e : poly K j →+* Γ(T,⊤) := eval₂Hom b.hom (fun k => R k.val)
  let p : Γ(space I K,U K j) ⟶ Γ(T,⊤) :=
    CommRingCat.ofHom (e.comp (chartEquiv K j).symm.toRingHom)
  have ep (x : poly K j) : p (chartEquiv K j x) = e x := by
    change e ((chartEquiv K j).symm (chartEquiv K j x)) = _
    rw [RingEquiv.symm_apply_apply]
  have pc : CommRingCat.ofHom ((chartEquiv K j).toRingHom.comp C) ≫ p = b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change p (chartEquiv K j (C a)) = b.hom a
    rw [ep]
    unfold e
    rw [eval₂Hom_C]
  have vals (k : I) : p (sectionEquiv K j (ratio K j k)) = R k := by
    by_cases h : k = j
    · subst k
      rw [ratio_diag,map_one,map_one,hj]
    · rw [← chartEquiv_X K j ⟨k,h⟩,ep]
      unfold e
      rw [eval₂Hom_X']
  let f := T.toSpecΓ ≫ Spec.map p ≫ (affine_U K j).isoSpec.inv
  refine ⟨f,?_⟩
  intro m
  have hm : m ⁻¹ᵁ U K j = ⊤ := by
    unfold m
    rw [Scheme.Hom.comp_preimage,Scheme.Opens.ι_preimage_self,Scheme.Hom.preimage_top]
  have read := n6ChartRead j p m hm (by simp only [m,f,Category.assoc])
  refine ⟨?_,?_,?_⟩
  · simp only [m,f,Category.assoc,chart_projection,← Spec.map_comp,pc]
    unfold b
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  · intro S u
    have hu : (u ≫ m) ⁻¹ᵁ U K j = ⊤ := by
      rw [Scheme.Hom.comp_preimage,hm,Scheme.Hom.preimage_top]
    refine ⟨hu,fun k => ?_⟩
    have he := Scheme.Hom.appLE_comp_appLE u m (U K j) ⊤ ⊤ hm.ge
      (by rw [Scheme.Hom.preimage_top])
    have ht : u.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) = u.appTop :=
      Scheme.Hom.appLE_eq_app u (U := ⊤)
    rw [read,ht] at he
    exact (ConcreteCategory.congr_hom he.symm (sectionEquiv K j (ratio K j k))).trans
      (congrArg u.appTop (vals k))
  · intro k
    rw [← vals k, ← read, Scheme.basicOpen_appLE, top_inf_eq, ratio_basicOpen]
    change _ = (m ⁻¹ᵁ U K j) ⊓ (m ⁻¹ᵁ U K k)
    rw [hm,top_inf_eq]

theorem n6SectionChartMorphism {X : Scheme.{0}} (β : X ⟶ Spec (.of K))
    (L : X.Modules) [Finite I] (t : I → Γ(L,⊤)) (j : I) :
    let D := fun k => n6SectionStalkOpen L (t k)
    let R := fun k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge (n6SectionRatio L t j k)
    ∃ f : (D j).toScheme ⟶ (U K j).toScheme,
      let m := f ≫ (U K j).ι
      m ≫ projection I K = (D j).ι ≫ β ∧
      (∀ (S : Scheme.{0}) (u : S ⟶ (D j).toScheme), ∃ hu : (u ≫ m) ⁻¹ᵁ U K j = ⊤,
        ∀ k, coord (u ≫ m) j hu k = u.appTop (R k)) ∧
      ∀ k, m ⁻¹ᵁ U K k = (D j).ι ⁻¹ᵁ D k := by
  intro D R
  obtain ⟨basic,diag,_⟩ := n6SectionRatioSystem L t
  have hj : R j = 1 := by
    unfold R
    rw [diag,map_one]
  obtain ⟨f,hbase,hcoord,hopen⟩ := n6ChartOfValues ((D j).ι ≫ β) j R hj
  refine ⟨f,hbase,hcoord,fun k => ?_⟩
  rw [hopen]
  unfold R
  rw [Scheme.basicOpen_appLE,top_inf_eq,basic]
  change ((D j).ι ⁻¹ᵁ D j) ⊓ ((D j).ι ⁻¹ᵁ D k) = _
  rw [Scheme.Opens.ι_preimage_self,top_inf_eq]

#print axioms n6SectionChartMorphism
end
end Q484.Projection
