import JResumeHeightJoint
import JQHeightPreimage
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open Q484.Height.SegreChart Q484.AddChange
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable (K : Type) [Field K] {n : ℕ}
    (p : space (Fin n) K ⟶ Spec (.of K))

theorem resumeBaseOfSections (a : Fin n)
    (h : (U K a).ι ≫ p = (affine_U K a).isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom
        ((jtSectionMap K a).comp (C : K →+* MvPolynomial {j : Fin n // j ≠ a} K)))) :
    (U K a).ι ≫ p = nativeSourceBase K a := by
  refine Eq.trans ?_ (jaaAffineIso_over K a)
  rw [jaaAffineIso_sections, Category.assoc, ← Spec.map_comp]
  exact h

theorem resumeClosedBasicOpen
    (base : ∀ i : Fin n, (U K i).ι ≫ p = nativeSourceBase K i)
    (compat : ∀ i j, pullback.fst
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (resumeLocalMap K p base i ≫ (U K i).ι) =
      pullback.snd
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) j).ι ≫ (resumeLocalMap K p base j ≫ (U K j).ι))
    (target : ∀ i j : Fin n × Fin n, ∀ x :
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).toScheme,
      (resumeLocalMap K p base i ≫ (U K i).ι) x ∈ U K j →
      (resumeJointIso K p base i).hom x ∈
        (chartSpec K i.1 i.2 ⁻¹ᵁ PrimeSpectrum.basicOpen (chartCoord K i.1 i.2 j.1 j.2)))
    (left : ∀ i j : Fin n × Fin n, ∀ x :
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).toScheme,
      (resumeJointIso K p base i).hom x ∈ PrimeSpectrum.basicOpen
        (chartMap K i.1 i.2 (chartCoord K i.1 i.2 j.1 i.2)) →
      pullback.fst p p x.1 ∈ U K j.1)
    (right : ∀ i j : Fin n × Fin n, ∀ x :
        (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).toScheme,
      (resumeJointIso K p base i).hom x ∈ PrimeSpectrum.basicOpen
        (chartMap K i.1 i.2 (chartCoord K i.1 i.2 i.1 j.2)) →
      pullback.snd p p x.1 ∈ U K j.2) :
    ∃ s : pullback p p ⟶ space (Fin n × Fin n) K, IsClosedImmersion s ∧
      ∀ i, (jointPivotOpen (pullback.fst p p) (pullback.snd p p) i).ι ≫ s =
        resumeLocalMap K p base i ≫ (U K i).ι := by
  apply resumeClosedFromCharts K p base compat
  intro i j x hx
  have he := target i j x hx
  rw [chartSpec_preimage_overlap] at he
  exact ⟨left i j x he.1, right i j x he.2⟩

end Q484.Projection.ProjectiveChart

