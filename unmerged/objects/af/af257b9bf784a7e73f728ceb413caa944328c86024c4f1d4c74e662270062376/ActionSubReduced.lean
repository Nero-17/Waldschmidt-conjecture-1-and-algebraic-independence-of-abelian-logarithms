import Q484.HeightFull.ActionSubDescent

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry ProductBase
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actionSubClosed (X : Scheme) (W : TopologicalSpace.Closeds X) :
    ∃ (Z : Scheme) (j : Z ⟶ X), IsClosedImmersion j ∧ IsReduced Z ∧ Set.range j = ↑W := by
  refine ⟨_,(vanishingIdeal W).subschemeι,inferInstance,?_,(vanishingIdeal W).range_subschemeι⟩
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover _ (vanishingIdeal W).subschemeCover.openCover]
  intro U
  change X.affineOpens at U
  change AlgebraicGeometry.IsReduced (Spec (.of (Γ(X, U.1) ⧸ (vanishingIdeal W).ideal U)))
  apply (AlgebraicGeometry.affine_isReduced_iff _).mpr
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [vanishingIdeal_ideal]
  exact PrimeSpectrum.isRadical_vanishingIdeal _

variable (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [IsGalois L K] [IsAlgClosed K] [CharZero K]

structure ActionSubDescentInput : Prop where
  descend : (∀ x : K, (∀ σ : K ≃ₐ[L] K, σ x = x) → ∃ z : L, algebraMap L K z = x) →
    ∀ (B : AbelianVariety L) (Z : Scheme) (j : Z ⟶ pullback B.variety.hom (fieldSpecMap L K)),
    IsClosedImmersion j → IsReduced Z →
    let S := baseSupport B K ⁻¹' Set.range j
    (0 : B.pointsOver K) ∈ S → (∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) →
    (∀ σ : K ≃ₐ[L] K, ∀ y, σ • y ∈ S ↔ y ∈ S) →
    ∃ (Y : Over (Spec (.of L))) (_ : GrpObj Y) (_ : IsCommMonObj Y)
      (i : Y ⟶ B.variety) (_ : IsMonHom i),
      IsClosedImmersion i.left ∧ Smooth Y.hom ∧
      Nonempty (↥(pullback Y.hom (fieldSpecMap L (AlgebraicClosure L)) : Scheme) ≃ₜ
        ↥(Set.range j)) ∧
      ((mapFieldPoints (L:=K) i).range : Set (B.pointsOver K)) = S


variable {L K}
theorem actionSubReduced (refs : ActionSubDescentInput L K) : ActionSubReferences L K where
  reduced B H := by
    intro _
    exact actionSubClosed (pullback B.variety.hom (fieldSpecMap L K))
      ⟨closure (baseSupport B K '' (H : Set (B.pointsOver K))),isClosed_closure⟩
  descend := refs.descend

#print axioms actionSubClosed
#print axioms actionSubReduced
end Q484.HeightFull
