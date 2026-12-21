import Q484.Projection.ProjectiveChartRatio
import JActualHeightRatioClosed

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {I J : Type} (K : Type) [Field K]

theorem actualRatioVariable [DecidableEq I] (a k : I) :
    jtSectionMap K a (if h : k = a then 1 else X ⟨k,h⟩) =
      sectionEquiv K a (ratio K a k) := by
  by_cases h : k = a
  · subst k
    rw [dif_pos rfl, map_one, ratio_diag, map_one]
  rw [dif_neg h]
  change sectionEquiv K a (jtChartMap K a (X ⟨k,h⟩)) = _
  rw [jtChartMap_X]
  apply congrArg (sectionEquiv K a)
  rw [HomogeneousLocalization.ext_iff_val]
  unfold jtRatio ratio
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.val_mk]
  simp only [pow_one]

theorem actualOverlapSections {R : Type} [CommRing R] (a c : I) (b d : J)
    (l : Γ(space I K, overlap K a c) →+* R)
    (r : Γ(space J K, overlap K b d) →+* R)
    (i : I) (j : J) :
    let old := fun x y => l (ratioRes K a c a c rfl x) * r (ratioRes K b d b d rfl y)
    let fresh := fun x y => l (ratioRes K a c c a (mul_comm _ _) x) *
      r (ratioRes K b d d b (mul_comm _ _) y)
    old i j = old c d * fresh i j ∧ old c d * fresh a b = 1 := by
  intro old fresh
  have transition (x : I) (y : J) : old x y = old c d * fresh x y := by
    unfold old fresh
    conv => lhs; rw [ratio_transition K a c x, ratio_transition K b d y, map_mul, map_mul]
    ac_rfl
  refine ⟨transition i j, ?_⟩
  rw [← transition a b]
  simp [old, ratioRes, ratio_diag]
end Q484.Projection.ProjectiveChart
