import Q484.Projection.VeroneseChart
import Q484.Projection.ProjectiveChartRatio
import Q484.Projection.ChartPullback
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3600000
variable {I K : Type} [Field K] {Y : Scheme.{0}} (e : Y ⟶ space I K)

def n6LocalRatio (f p : MvPolynomial I K) (hf : f ∈ grading I K 1)
    (hp : p ∈ grading I K 1) : Γ(Y,e ⁻¹ᵁ Proj.basicOpen (grading I K) f) :=
  e.app _ (Proj.awayToSection (grading I K) f
    (Away.mk (grading I K) hf 1 p (by simpa using hp)))

theorem n6LocalRatio_self (f : MvPolynomial I K) (hf : f ∈ grading I K 1) :
    n6LocalRatio e f f hf hf = 1 := by
  have h : Away.mk (grading I K) hf 1 f (by simpa using hf) = 1 := by
    apply (ext_iff_val _ _).mpr
    rw [Away.val_mk,Localization.mk_eq_mk']
    have hu : IsUnit (algebraMap _ (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit _
    apply hu.mul_right_cancel
    simpa using IsLocalization.mk'_spec (Localization.Away f) f
      (⟨f^1,⟨1,rfl⟩⟩ : Submonoid.powers f)
  unfold n6LocalRatio
  rw [h,map_one,map_one]

theorem n6LocalRatio_specialize (i : I) (p : MvPolynomial I K) (hp : p ∈ grading I K 1) :
    n6LocalRatio e (X i) p (degree_X K i) hp =
      e.app (U K i) (chartEquiv K i (specialize K i p)) := by
  let z := Away.mk (grading I K) (degree_X K i) 1 p (by simpa using hp)
  have hz : specializeLoc K i (forgetDegree K i z) = specialize K i p :=
    specializeLoc_mk K i 1 p _
  rw [← hz]
  change e.app _ (sectionEquiv K i z) =
    e.app _ (sectionEquiv K i (ProjectiveChart.homogenize K i
      (specializeLoc K i (forgetDegree K i z))))
  rw [homogenize_specialize]

theorem n6LocalLinearRatios [IsClosedImmersion e] {g : ℕ}
    (j : Option (Fin g)) (v : Option (Fin g) → MvPolynomial I K)
    (hv : ∀ k, v k ∈ grading I K 1) :
    let D := e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)
    let r := fun k => n6LocalRatio e (v j) (v k) (hv j) (hv k)
    r j = 1 ∧ ∃ f : D.toScheme ⟶ (U K j).toScheme,
      f ≫ (U K j).ι ≫ projection _ K = D.ι ≫ e ≫ projection _ K ∧
      ∀ k, (f ≫ (U K j).ι).appLE (U K j) ⊤ (by
        rw [Scheme.Hom.comp_preimage,Scheme.Opens.ι_preimage_self,Scheme.Hom.preimage_top])
        (sectionEquiv K j (ratio K j k)) =
          D.ι.appLE D ⊤ D.ι_preimage_self.ge (r k) := by
  intro D r
  have diag : r j = 1 := n6LocalRatio_self e _ _
  let V := Proj.basicOpen (grading I K) (v j)
  have hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen _ _ (hv j) (by decide)
  have hD : IsAffineOpen D := hV.preimage e
  let b := (e.app V).hom.comp ((Proj.awayToSection (grading I K) (v j)).hom.comp
    ((fromZeroRingHom (grading I K) (.powers (v j))).comp (constants I K)))
  let a : poly K j →+* Γ(Y,D) := eval₂Hom b (fun k => r k.val)
  let u := CommRingCat.ofHom (a.comp (chartEquiv K j).symm.toRingHom)
  let f := hD.isoSpec.hom ≫ Spec.map u ≫ (affine_U K j).isoSpec.inv
  refine ⟨diag,f,?_,?_⟩
  · have hc : CommRingCat.ofHom ((chartEquiv K j).toRingHom.comp C) ≫ u =
        CommRingCat.ofHom b := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      change a ((chartEquiv K j).symm (chartEquiv K j (C x))) = b x
      rw [RingEquiv.symm_apply_apply]
      simp [a] <;> rfl
    let S := Proj.basicOpenIsoSpec (grading I K) (v j) (hv j) (by decide)
    have ht : S.inv ≫ V.ι ≫ Proj.toSpecZero (grading I K) =
        Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading I K) (.powers (v j)))) := by
      rw [← Category.assoc]
      exact Proj.awayι_toSpecZero (grading I K) (v j) (hv j) (by decide)
    have hs : Spec.map (Proj.awayToSection (grading I K) (v j)) = hV.isoSpec.inv ≫ S.hom := by
      change _ = hV.isoSpec.inv ≫ hV.isoSpec.hom ≫ _
      rw [Iso.inv_hom_id_assoc]
    have he := IsAffineOpen.SpecMap_appLE_fromSpec e hV hD le_rfl
    rw [Scheme.Hom.appLE_eq_app] at he
    apply (cancel_epi hD.isoSpec.inv).mp
    simp only [f,Category.assoc,Iso.inv_hom_id_assoc,chart_projection,← Spec.map_comp,hc]
    change Spec.map (CommRingCat.ofHom (constants I K) ≫
      CommRingCat.ofHom (fromZeroRingHom (grading I K) (.powers (v j))) ≫
      Proj.awayToSection (grading I K) (v j) ≫ e.app V) = _
    rw [Spec.map_comp,Spec.map_comp,Spec.map_comp,hs,← ht]
    simp only [Category.assoc,Iso.hom_inv_id_assoc,projection]
    change Spec.map (e.app V) ≫ hV.fromSpec ≫ projection I K = _
    rw [← Category.assoc, he]
    simp only [IsAffineOpen.fromSpec,Category.assoc,projection] <;> rfl
  · intro k
    haveI : IsAffine D.toScheme := hD
    have hx : (f ≫ (U K j).ι).appLE (U K j) ⊤ (by
        rw [Scheme.Hom.comp_preimage,Scheme.Opens.ι_preimage_self,Scheme.Hom.preimage_top]) =
        u ≫ D.ι.appLE D ⊤ D.ι_preimage_self.ge := by
      apply Spec.map_injective
      apply (cancel_mono (affine_U K j).fromSpec).mp
      rw [IsAffineOpen.SpecMap_appLE_fromSpec _ _ (isAffineOpen_top _),Spec.map_comp]
      have hi := IsAffineOpen.SpecMap_appLE_fromSpec D.ι hD (isAffineOpen_top _) D.ι_preimage_self.ge
      have hf : Spec.map u ≫ (affine_U K j).fromSpec = hD.isoSpec.inv ≫ f ≫ (U K j).ι := by
        simp only [f,IsAffineOpen.fromSpec,Category.assoc,Iso.inv_hom_id_assoc]
      have hi' : Spec.map (D.ι.appLE D ⊤ D.ι_preimage_self.ge) ≫ hD.isoSpec.inv =
          (isAffineOpen_top D.toScheme).fromSpec := by
        apply (cancel_mono D.ι).mp
        rw [Category.assoc]
        exact hi
      rw [Category.assoc (Spec.map (D.ι.appLE D ⊤ D.ι_preimage_self.ge)) (Spec.map u),
        hf, ← Category.assoc (Spec.map (D.ι.appLE D ⊤ D.ι_preimage_self.ge)) hD.isoSpec.inv,
        hi']
    rw [hx]
    have hval : u (sectionEquiv K j (ratio K j k)) = r k := by
      by_cases h : k = j
      · subst k
        rw [ratio_diag,map_one,map_one,diag]
      · rw [← chartEquiv_X K j ⟨k,h⟩]
        change a ((chartEquiv K j).symm (chartEquiv K j (X ⟨k,h⟩))) = _
        rw [RingEquiv.symm_apply_apply]
        simp [a]
    exact congrArg (D.ι.appLE D ⊤ D.ι_preimage_self.ge) hval
end
end Q484.Projection
