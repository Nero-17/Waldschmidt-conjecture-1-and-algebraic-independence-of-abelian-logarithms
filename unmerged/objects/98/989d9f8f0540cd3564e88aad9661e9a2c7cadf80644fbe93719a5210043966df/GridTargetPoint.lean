import Q484.HeightDisk.LongPointRange
import Q484.HeightFull.LongDivisionLabel
namespace Q484.HeightDisk
open Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
theorem gridTargetPoint {L : Type} [NormedField L] [IsUltrametricDist L]
    (E : WeierstrassCurve L) (p : ℕ) [hp : Fact p.Prime]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (P : E.toAffine.Point) (hU : (p:ℝ)^12 ≤ ‖affineCoords E.toAffine P false‖) :
    let U := affineCoords E.toAffine P false
    let v := affineCoords E.toAffine P true
    (v^2 + E.a₁*U*v + E.a₃*v = U^3 + E.a₂*U^2 + E.a₄*U + E.a₆) ∧
      v ≠ 0 ∧ ‖-1/v‖ < 1 ∧ ‖-U/v‖ ≤ ((p:ℝ)^6)⁻¹ := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have big := (one_lt_pow₀ hp1 (by decide : 12 ≠ 0)).trans_le hU
  cases P with
  | zero =>
    change 1 < ‖(0:L)‖ at big
    rw [norm_zero] at big
    exact (not_lt_of_ge zero_le_one big).elim
  | some U v h =>
    have he : v^2 + E.a₁*U*v + E.a₃*v = U^3 + E.a₂*U^2 + E.a₄*U + E.a₆ := by
      have eq := (equation_iff _ _).mp h.1
      linear_combination eq
    exact ⟨he,largeXSmallT U v hp1 (largeXNorm E U v h1 h2 h3 h4 h6 he big) hU⟩
#print axioms gridTargetPoint
end Q484.HeightDisk

