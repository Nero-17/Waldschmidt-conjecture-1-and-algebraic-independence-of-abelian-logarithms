import JXHeightScale
import JTHeightRatio
import JSHeightDehom
open MvPolynomial Q484.Height.SegreChart
open scoped Classical
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {ι : Type} (K : Type) [Field K] (i : ι)
noncomputable def jxVal : chartRing K i →+* Localization.Away (X i : MvPolynomial ι K) :=
  algebraMap (chartRing K i) (Localization.Away (X i : MvPolynomial ι K))
theorem jxRatio_mul (j : {j : ι // j ≠ i}) :
    (jtRatio K i j).val *
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X i) =
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X j.val) := by
  rw [jtRatio, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  have h := IsLocalization.mk'_spec
    (Localization.Away (X i : MvPolynomial ι K))
    (X j.val) (⟨X i, ⟨1, pow_one _⟩⟩ : Submonoid.powers (X i : MvPolynomial ι K))

  first | exact h | rw [mul_comm]; exact h

theorem jxScaled (p : MvPolynomial ι K) (n : ℕ) (hp : p.IsHomogeneous n) :
    (jtChartMap K i (dehom K i p)).val *
      (algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X i)) ^ n =
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) p := by
  refine homogeneous_scale_hom
    ((jxVal K i).comp ((jtChartMap K i).comp (dehom K i).toRingHom))
    (algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)))
    (algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X i))
    ?_ ?_ p hp
  · intro c
    change (jtChartMap K i (dehom K i (C c))).val = _
    have e : dehom K i (C c) = C c := by simp [dehom]
    rw [e, jtChartMap, eval₂Hom_C, RingHom.comp_apply]
    change ((HomogeneousLocalization.mk ⟨0, constants ι K c, 1, one_mem _⟩ :
      chartRing K i).val) = _
    rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    change IsLocalization.mk' (Localization.Away (X i : MvPolynomial ι K)) (C c)
      (1 : Submonoid.powers (X i : MvPolynomial ι K)) = _
    rw [IsLocalization.mk'_one]
  · intro j
    change (jtChartMap K i (dehom K i (X j))).val * _ = _
    by_cases h : j = i
    · subst j
      rw [dehom_pivot, map_one]
      simp
    · have e : dehom K i (X j) = X ⟨j, h⟩ := dehom_nonpivot K i ⟨j,h⟩
      rw [e, jtChartMap_X]
      exact jxRatio_mul K i ⟨j,h⟩

theorem jxFraction (z : chartRing K i) (p : MvPolynomial ι K) (n : ℕ)
    (hp : p.IsHomogeneous n)
    (hz : z.val * algebraMap (MvPolynomial ι K)
      (Localization.Away (X i : MvPolynomial ι K)) (X i ^ n) =
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) p) :
    jtChartMap K i (dehom K i p) = z := by
  have hu : IsUnit (algebraMap (MvPolynomial ι K)
      (Localization.Away (X i : MvPolynomial ι K)) (X i)) :=
    IsLocalization.map_units _ (⟨X i, 1, pow_one _⟩ : Submonoid.powers (X i : MvPolynomial ι K))
  rw [map_pow] at hz
  apply HomogeneousLocalization.val_injective
  exact (hu.pow n).mul_left_inj.mp ((jxScaled K i p n hp).trans hz.symm)
end Q484.Projection.ProjectiveChart

