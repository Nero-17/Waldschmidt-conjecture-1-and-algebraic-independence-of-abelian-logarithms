import JXHeightFraction
import JYHeightGenerated
import JYHeightDegree
open MvPolynomial Q484.Height.SegreChart AlgebraicGeometry CategoryTheory
open scoped Classical
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {ι : Type} (K : Type) [Field K] (i : ι)

theorem jyChartSurjective : Function.Surjective (jtChartMap K i) := by
  intro z
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (grading ι K) (degree_X K i) z
  have hn : p ∈ grading ι K n := by simpa [smul_eq_mul] using hp
  refine ⟨dehom K i p, jxFraction K i _ p n ((jyGrading_iff K p n).mp hn) ?_⟩
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial ι K)) p
    (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : MvPolynomial ι K))

theorem jyGenerated : jvGenerated K i :=
  jvGenerated_of_surjective K i (jyChartSurjective K i)

noncomputable def jyChartEquiv :
    MvPolynomial {j : ι // j ≠ i} K ≃+* chartRing K i :=
  jvChartEquiv K i (jyGenerated K i)

theorem jyProjectiveLocalClosed {I J : Type} [DecidableEq I] [DecidableEq J]
    (a : I) (b : J) :
    ∃ g : Spec (.of (MvPolynomial ({u : I // u ≠ a} ⊕ {v : J // v ≠ b}) K)) ⟶
      (U K (a,b) : Scheme), IsClosedImmersion g ∧
      g ≫ (standardChartIso K (a,b)).hom = chartSpec K a b ≫
        Spec.map (CommRingCat.ofHom (jyChartEquiv K (a,b)).symm.toRingHom) :=
  jvLocalClosed K a b (jyGenerated K (a,b))

#print axioms jyProjectiveLocalClosed
end Q484.Projection.ProjectiveChart
