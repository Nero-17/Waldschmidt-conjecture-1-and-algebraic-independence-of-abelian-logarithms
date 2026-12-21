import JActualMilneCpAmbient
namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Refs25 CategoryTheory.Limits
open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Arch
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open Module
def milneCanonicalCut : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m),
      u ≫ projection (Fin m) K = A.variety.hom →
      Nonempty (Γ(A.variety.left,u ⁻¹ᵁ U K i) →ₐ[K] ℂ) →
      (∃ q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i),
        ∀ p, q p = u.app (ProjectiveChart.U K i) (chartEquiv K i p)) →
      ∃ q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i),
        (∀ p, q p = u.app (ProjectiveChart.U K i) (chartEquiv K i p)) ∧
        Q484.ChartFull.characterCutoff84 E u i q

theorem milneCanonicalCutIff :
    milneCanonicalCut ↔ (∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterCutoff84 E u i q) := by
  constructor
  · intro h K _ _ _ A E m u _ i q
    unfold Q484.ChartFull.characterCutoff84
    intro U' hU coord g hu hq hn
    obtain ⟨q',hq',hcut⟩ := h E u i hu hn ⟨q,hq⟩
    have heq : q = q' := by
      apply DFunLike.ext
      intro p
      exact (hq p).trans (hq' p).symm
    subst q'
    exact hcut hu hq hn
  · intro h K _ _ _ A E m u _ i _ _ hex
    obtain ⟨q,hq⟩ := hex
    exact ⟨q,hq,h E u i q⟩

end Q484.Main
