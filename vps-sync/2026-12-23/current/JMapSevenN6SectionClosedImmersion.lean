import JMapSevenN6SectionProjectiveGlue
import JMapSevenN6SectionGeneratingCover
import Q484.Projection.ProjectiveChartConstants
import Q484.Projection.TotalAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart MvPolynomial
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
private theorem n6ClosedScalar {K I : Type} [Field K]
    (Y : Over (Spec (.of K))) (f : Y.left ⟶ space I K)
    (hf : f ≫ projection I K = Y.hom) (i : I) (hV : IsAffineOpen (f ⁻¹ᵁ U K i))
    (a : K) :
    f.app (U K i) (chartEquiv K i (C a)) =
      algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i) a := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec f (affine_U K i) hV le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  have he : CommRingCat.ofHom ((chartEquiv K i).toRingHom.comp C) ≫ f.app (U K i) =
      CommRingCat.ofHom (algebraMap K Γ(Y.left,f ⁻¹ᵁ U K i)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← chart_projection, ← Category.assoc (affine_U K i).isoSpec.inv]
    change Spec.map (f.app (U K i)) ≫ (affine_U K i).fromSpec ≫ projection I K = _
    rw [← Category.assoc (Spec.map (f.app (U K i))), h, Category.assoc, hf]
    exact sectionAlgebra_fromSpec (A := Y) _ hV
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) a

variable {K I : Type} [Field K]

private theorem n6ClosedLocal (Y : Over (Spec (.of K))) (e : Y.left ⟶ space I K)
    (he : e ≫ projection I K = Y.hom) (j : I) (D : Y.left.Opens)
    (hd : e ⁻¹ᵁ U K j = D) (ha : IsAffineOpen D)
    (r : I → Γ(Y.left,D)) (hs : Function.Surjective (aeval r : MvPolynomial I K →ₐ[K] Γ(Y.left,D)))
    (hc : ∀ k, e.appLE (U K j) D hd.ge (sectionEquiv K j (ratio K j k)) = r k) :
    Function.Surjective (e.app (U K j)) := by
  subst D
  simp only [Scheme.Hom.appLE_eq_app] at hc
  intro y
  obtain ⟨p,rfl⟩ := hs y
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨chartEquiv K j (C a), ?_⟩
    rw [aeval_C]
    exact n6ClosedScalar Y e he j ha a
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
  | mul_X p k hp =>
    obtain ⟨u,hu⟩ := hp
    exact ⟨u * sectionEquiv K j (ratio K j k), by rw [map_mul, hu, hc, map_mul, aeval_X]⟩

private theorem n6ClosedRestrict {X Y : Scheme.{0}} (e : X ⟶ Y) (V : Y.Opens)
    (h : Function.Surjective (e.app V)) :
    Function.Surjective (e ∣_ V).appTop := by
  change Function.Surjective (e ∣_ V).appTop.hom
  rw [morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.surjective_respectsIso.cancel_right_isIso]
  change Function.Surjective (Scheme.Hom.app e (V.ι ''ᵁ ⊤)).hom
  rw [Scheme.Opens.ι_image_top]
  exact h

/-- Keeping the structural morphism in the over-object fixes the scalar
action on the section ring before the coordinates are substituted. -/
abbrev n6SectionAevalSurjective (Y : Over (Spec (.of K))) (D : Y.left.Opens)
    (r : I → Γ(Y.left,D)) : Prop :=
  Function.Surjective (aeval r : MvPolynomial I K →ₐ[K] Γ(Y.left,D))

theorem n6SectionClosedImmersion {X : Scheme.{0}} (β : X ⟶ Spec (.of K))
    (L : X.Modules) [Finite I] (t : I → Γ(L,⊤))
    (gen : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ ∃ h : Γ(L,⊤),
      W ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h W ∈
        Submodule.span Γ(X,W) (Set.range (fun j => n6SectionValue L (t j) W)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective (Over.mk β)
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j)) :
    ∃ e : X ⟶ space I K, IsClosedImmersion e ∧ e ≫ projection I K = β ∧
      ∀ j, ∃ hd : e ⁻¹ᵁ U K j = n6SectionStalkOpen L (t j), ∀ k,
        e.appLE (U K j) (n6SectionStalkOpen L (t j)) hd.ge
          (sectionEquiv K j (ratio K j k)) = n6SectionRatio L t j k := by
  obtain ⟨_,_,_,glue⟩ := n6SectionProjectiveGlue β L t
  obtain ⟨e,_,_,he,hc⟩ := glue (n6SectionGeneratingCover L t gen).1
  refine ⟨e,?_,he,hc⟩
  rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun j : I => ⟨U K j,affine_U K j⟩) (ProjectiveChart.cover I K)]
  intro j
  obtain ⟨hd,hr⟩ := hc j
  have ha : IsAffineOpen (e ⁻¹ᵁ U K j) := hd.symm ▸ aff j
  exact ⟨ha, n6ClosedRestrict e (U K j)
    (n6ClosedLocal (Over.mk β) e he j _ hd (aff j) (n6SectionRatio L t j) (surj j) hr)⟩

#print axioms n6SectionClosedImmersion
end Q484.Projection
