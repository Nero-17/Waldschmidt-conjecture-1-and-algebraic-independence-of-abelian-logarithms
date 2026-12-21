import JPackSevenChartUnit
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven

theorem n7_chart_change_radius {K L I : Type} [Field K] [NontriviallyNormedField L]
    (Z : Spec (.of L) ⟶ space I K) (r i : I) (hr : inChart Z r)
    (hu : ∀ k, ‖affineCoord Z r hr k‖ ≤ 1) {c : ℝ} (hc : 0 < c)
    (hi : c ≤ ‖affineCoord Z r hr i‖) :
    ∃ h : inChart Z i, ∀ k, ‖affineCoord Z i h k‖ ≤ 1 / c := by
  have h : inChart Z i := (affineCoord_ne Z r hr i).mp (norm_pos_iff.mp (hc.trans_le hi))
  refine ⟨h,?_⟩
  intro k
  apply (le_div_iff₀ hc).mpr
  calc
    ‖affineCoord Z i h k‖ * c ≤ ‖affineCoord Z i h k‖ * ‖affineCoord Z r hr i‖ :=
      mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    _ = ‖affineCoord Z r hr i * affineCoord Z i h k‖ := by rw [norm_mul,mul_comm]
    _ = ‖affineCoord Z r hr k‖ := by rw [← affineCoord_mul Z r i hr h k]
    _ ≤ 1 := hu k

end Q484.PackSeven
