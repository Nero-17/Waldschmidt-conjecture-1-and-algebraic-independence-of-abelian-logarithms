import JMapSevenN6SectionClosedImmersion
import JMapSevenN6OriginalCartierIdeal

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart Q484.Local
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private theorem n6CartierOnGivenChart {K I : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I)
    (W : A.variety.left.Opens) (eq : W = e ⁻¹ᵁ U K i)
    (δ : Γ(A.variety.left,W)) (hn : δ ≠ 0) :
    let D := A.variety.left.basicOpen δ
    Dense (D : Set A.variety.left) ∧
      ∃ (E : Over (Spec (.of K))) (j : E ⟶ A.variety),
        EffectiveCartierImmersion j.left ∧
        Set.range j.left = (D : Set A.variety.left)ᶜ ∧
        ∀ b : Γ(A.variety.left,W), j.left.app W b = 0 ↔ δ ∣ b := by
  subst W
  have onto : Function.Surjective
      (fun p : poly K i => e.app (U K i) (chartEquiv K i p)) :=
    (e.app_surjective (U K i) (affine_U K i)).comp (chartEquiv K i).surjective
  obtain ⟨p,hp⟩ := onto δ
  obtain ⟨_,_,_,f,_,_,_,_,_,E,j,hj,_,rangeJ,_,ideal⟩ :=
    n6OriginalCartierIdeal A e he i p δ hp.symm hn
  exact ⟨(dense_affine_basicOpen A ((affine_U K i).preimage e) δ hn).2,
    E,j,hj,rangeJ,ideal⟩

theorem n6ActualDeltaCartier {K I : Type} [Field K] [Finite I] (A : AbelianVariety K)
    (L : A.variety.left.Modules) (t : I → Γ(L,⊤))
    (gen : ∀ x : A.variety.left, ∃ V : A.variety.left.Opens, x ∈ V ∧ ∃ h : Γ(L,⊤),
      V ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h V ∈
        Submodule.span Γ(A.variety.left,V) (Set.range (fun j => n6SectionValue L (t j) V)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective A.variety
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j))
    (i : I) (W : A.variety.left.Opens) (hw : W = n6SectionStalkOpen L (t i))
    (δ : Γ(A.variety.left,W)) (hn : δ ≠ 0) :
    let D := A.variety.left.basicOpen δ
    Dense (D : Set A.variety.left) ∧
      ∃ (E : Over (Spec (.of K))) (j : E ⟶ A.variety),
        EffectiveCartierImmersion j.left ∧
        Set.range j.left = (D : Set A.variety.left)ᶜ ∧
        ∀ b : Γ(A.variety.left,W), j.left.app W b = 0 ↔ δ ∣ b := by
  obtain ⟨e,closed,he,charts⟩ :=
    n6SectionClosedImmersion A.variety.hom L t gen aff surj
  obtain ⟨chart,_⟩ := charts i
  exact n6CartierOnGivenChart A e he i W (hw.trans chart.symm) δ hn

#print axioms n6ActualDeltaCartier
end Q484.Projection
