import JTHeightDehom
import JTHeightRatio

namespace Q484.Projection.ProjectiveChart
open MvPolynomial Q484.Height.SegreChart
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {ι : Type} (K : Type) [Field K] (i : ι)

noncomputable def juDehom :
    chartRing K i →+* MvPolynomial {j : ι // j ≠ i} K :=
  (dehomAway K i).comp
    (algebraMap (chartRing K i) (Localization.Away (X i : MvPolynomial ι K)))
theorem juDehom_ratio (j : {j : ι // j ≠ i}) :
    juDehom K i (jtRatio K i j) = X j := by
  let s : Submonoid.powers (X i : MvPolynomial ι K) := ⟨X i, 1, pow_one _⟩
  have h : (jtRatio K i j).val *
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X i) =
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X j.val) := by
    unfold jtRatio
    rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    change IsLocalization.mk' (Localization.Away (X i : MvPolynomial ι K)) (X j.val) s *
      algebraMap _ _ s.val = _
    simpa only [mul_comm] using IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial ι K)) (X j.val) s
  change dehomAway K i (jtRatio K i j).val = X j
  simpa only [map_mul, dehomAway_map, dehom_pivot, dehom_nonpivot, mul_one] using
    congrArg (dehomAway K i) h

theorem juDehom_C (c : K) :
    juDehom K i (algebraMap ↥(grading ι K 0) (chartRing K i) (constants ι K c)) = C c := by
  rw [juDehom, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  change dehomAway K i
    ((HomogeneousLocalization.mk ⟨0, constants ι K c, 1, one_mem _⟩ :
      chartRing K i).val) = C c
  rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
  change dehomAway K i (IsLocalization.mk'
    (Localization.Away (X i : MvPolynomial ι K)) (C c)
      (1 : Submonoid.powers (X i : MvPolynomial ι K))) = C c
  rw [IsLocalization.mk'_one, dehomAway_map]
  simp [dehom]
noncomputable def juSectionDehom :=
  (juDehom K i).comp (sectionEquiv K i).symm.toRingHom

end Q484.Projection.ProjectiveChart
