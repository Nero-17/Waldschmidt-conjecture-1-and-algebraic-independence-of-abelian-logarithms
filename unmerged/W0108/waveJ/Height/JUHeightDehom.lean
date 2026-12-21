import JTHeightDehom
import JTHeightRatio

namespace Q484.Projection.ProjectiveChart
open MvPolynomial Q484.Height.SegreChart
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} (K : Type) [Field K] (i : ι)

noncomputable def juDehom :
    chartRing K i →+* MvPolynomial {j : ι // j ≠ i} K where
  toFun x := dehomAway K i x.val
  map_zero' := map_zero (dehomAway K i)
  map_one' := map_one (dehomAway K i)
  map_add' x y := map_add (dehomAway K i) x.val y.val
  map_mul' x y := map_mul (dehomAway K i) x.val y.val

theorem juDehom_ratio (j : {j : ι // j ≠ i}) :
    juDehom K i (jtRatio K i j) = X j := by
  let s : Submonoid.powers (X i : MvPolynomial ι K) := ⟨X i, 1, pow_one _⟩
  have h : (jtRatio K i j).val *
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X i) =
      algebraMap (MvPolynomial ι K) (Localization.Away (X i : MvPolynomial ι K)) (X j.val) := by
    change IsLocalization.mk' (Localization.Away (X i : MvPolynomial ι K)) (X j.val) s *
      algebraMap _ _ s.val = _
    exact IsLocalization.mk'_spec _ _ _
  change dehomAway K i (jtRatio K i j).val = X j
  simpa only [map_mul, dehomAway_map, dehom_pivot, dehom_nonpivot, mul_one] using
    congrArg (dehomAway K i) h

theorem juDehom_C (c : K) :
    juDehom K i (algebraMap ↥(grading ι K 0) (chartRing K i) (constants ι K c)) = C c := by
  change dehomAway K i (algebraMap (MvPolynomial ι K)
    (Localization.Away (X i : MvPolynomial ι K)) (C c)) = C c
  rw [dehomAway_map]
  simp [dehom]

noncomputable def juSectionDehom :=
  (juDehom K i).comp (sectionEquiv K i).symm.toRingHom

end Q484.Projection.ProjectiveChart
