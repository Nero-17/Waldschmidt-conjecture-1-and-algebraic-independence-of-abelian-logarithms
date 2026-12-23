import Q484.Geometry.Abelian
import Q484.Geometry.AffineEval
import Q484.Projection.ProjectiveChartEquiv
import Mathlib.AlgebraicGeometry.Pullbacks

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem n7AffineBaseChange {K : Type} [Field K] (M : Type) [Field M] [Algebra K M]
    (A : Over (Spec (.of K))) (V : A.left.Opens) (hV : IsAffineOpen V) :
    let B := Γ(A.left,V)
    let S := M ⊗[K] B
    let p := pullback.fst (fieldSpecMap K M) A.hom
    let q := pullback.snd (fieldSpecMap K M) A.hom
    let W := q ⁻¹ᵁ V
    let inc : B →ₐ[K] S := Algebra.TensorProduct.includeRight
    ∃ e : Spec (.of S) ≅ W.toScheme,
      e.hom ≫ W.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap M S)) ∧
      e.hom ≫ W.ι ≫ q = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.fromSpec := by
  intro B S p q W inc
  let g := Spec.map (CommRingCat.ofHom (algebraMap K B))
  have hg : V.ι ≫ A.hom = hV.isoSpec.hom ≫ g := by
    rw [← cancel_epi hV.isoSpec.inv, Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    exact sectionAlgebra_fromSpec (A := A) V hV
  have square : IsPullback (W.ι ≫ p) (q ∣_ V) (fieldSpecMap K M) (V.ι ≫ A.hom) :=
    (isPullback_morphismRestrict q V).flip.paste_horiz
      (IsPullback.of_hasPullback (fieldSpecMap K M) A.hom)
  have chart : IsPullback (W.ι ≫ p) ((q ∣_ V) ≫ hV.isoSpec.hom) (fieldSpecMap K M) g := by
    refine square.of_iso (Iso.refl _) (Iso.refl _) hV.isoSpec (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simpa only [Iso.refl_hom,Category.comp_id] using hg
  let e := (pullbackSpecIso K M B).symm ≪≫ chart.isoPullback.symm
  have first : e.hom ≫ W.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap M S)) := by
    change ((pullbackSpecIso K M B).inv ≫ chart.isoPullback.inv) ≫ (W.ι ≫ p) = _
    rw [Category.assoc,chart.isoPullback_inv_fst]
    exact pullbackSpecIso_inv_fst' K M B
  have second : e.hom ≫ (q ∣_ V) ≫ hV.isoSpec.hom =
      Spec.map (CommRingCat.ofHom inc.toRingHom) := by
    change ((pullbackSpecIso K M B).inv ≫ chart.isoPullback.inv) ≫
      ((q ∣_ V) ≫ hV.isoSpec.hom) = _
    rw [Category.assoc,chart.isoPullback_inv_snd]
    exact pullbackSpecIso_inv_snd K M B
  refine ⟨e,first,?_⟩
  rw [← second, IsAffineOpen.fromSpec, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, morphismRestrict_ι]

theorem n7TensorBaseChangeOpen {K : Type} [Field K] (M : Type) [Field M] [Algebra K M]
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (_hproj : f ≫ projection I K = A.variety.hom) (j : I) :
    let V := f ⁻¹ᵁ U K j
    let hV : IsAffineOpen V := (affine_U K j).preimage f
    let B := Γ(A.variety.left,V)
    let S := M ⊗[K] B
    let d := fun i : I => f.app (U K j) (sectionEquiv K j (ratio K j i))
    let p := pullback.fst (fieldSpecMap K M) A.variety.hom
    let q := pullback.snd (fieldSpecMap K M) A.variety.hom
    let W := q ⁻¹ᵁ V
    let inc : B →ₐ[K] S := Algebra.TensorProduct.includeRight
    ∃ e : Spec (.of S) ≅ W.toScheme,
      e.hom ≫ W.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap M S)) ∧
      e.hom ≫ W.ι ≫ q = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.fromSpec ∧
      ∀ i, inc (d i) = (1 : M) ⊗ₜ[K] d i := by
  intro V hV B S d p q W inc
  obtain ⟨e,hp,hq⟩ := n7AffineBaseChange M A.variety V hV
  exact ⟨e,hp,hq,fun _ => rfl⟩

#print axioms n7TensorBaseChangeOpen
end Q484.PackSeven
