import JMGeoChartActual
open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
variable {I K L : Type} [Field K] [NormedField L]
    {y : Spec (.of L) ⟶ space I K} {x z : I → L}

theorem corpet_normalized_unit_multiple
    (hx : Normalized y x) (hz : Normalized y z) :
    ∃ u : Lˣ, ‖(u : L)‖ = 1 ∧ ∀ i, z i = (u : L) * x i := by
  obtain ⟨j, hj⟩ := hx.unit
  have hy := (hx.mem j).mp (show x j ≠ 0 by rw [hj]; exact one_ne_zero)
  have hn := (hz.mem j).mpr hy
  have eq (i : I) : z i = z j * x i := by
    have h : x i = affineCoord y j hy i := by
      simpa only [hj, one_mul] using hx.chart j hy i
    rw [h]
    exact hz.chart j hy i
  refine ⟨Units.mk0 (z j) hn, ?_, eq⟩
  change ‖z j‖ = 1
  obtain ⟨k, hk⟩ := hz.unit
  apply le_antisymm (hz.bound j)
  calc
    (1 : ℝ) = ‖z k‖ := by rw [hk, norm_one]
    _ = ‖z j‖ * ‖x k‖ := by rw [eq k, norm_mul]
    _ ≤ ‖z j‖ := mul_le_of_le_one_right (norm_nonneg _) (hx.bound k)

theorem corpet_normalized_norm_eq
    (hx : Normalized y x) (hz : Normalized y z) (i : I) :
    ‖x i‖ = ‖z i‖ := by
  obtain ⟨u, hu, h⟩ := corpet_normalized_unit_multiple hx hz
  rw [h i, norm_mul, hu, one_mul]
end Q484.Main
