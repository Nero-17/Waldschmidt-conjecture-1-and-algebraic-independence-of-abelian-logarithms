import JPackSevenIdealDistance
namespace Q484.PackSeven
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

include p in
theorem n7_cross_coordinate_lower {I : Type*}
    (X Z : I → L) (i j : I) {c : ℝ}
    (hZj : ‖Z j‖ = 1) (hXj : ‖X j‖ ≤ 1)
    (hXi : c ≤ ‖X i‖) (hcross : ‖X i * Z j - X j * Z i‖ < c) :
    c ≤ ‖Z i‖ := by
  by_contra! hZi
  have hsmall : ‖X j * Z i‖ < c := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hXj).trans_lt hZi
  have hlarge : c ≤ ‖X i * Z j‖ := by
    rw [norm_mul,hZj,mul_one]
    exact hXi
  have hu : ‖X i * Z j - X j * Z i + X j * Z i‖ < c := by
    rcases le_total ‖X i * Z j - X j * Z i‖ ‖X j * Z i‖ with h|h
    · exact (n7_ball_add p L _ _ h).trans_lt hsmall
    · rw [add_comm]
      exact (n7_ball_add p L _ _ h).trans_lt hcross
  rw [sub_add_cancel] at hu
  exact (not_lt_of_ge hlarge) hu

include p in
theorem n7_cross_coordinate_ne_zero {I : Type*}
    (X Z : I → L) (i j : I) {c : ℝ} (hc : 0 < c)
    (hZj : ‖Z j‖ = 1) (hXj : ‖X j‖ ≤ 1)
    (hXi : c ≤ ‖X i‖) (hcross : ‖X i * Z j - X j * Z i‖ < c) :
    Z i ≠ 0 :=
  norm_pos_iff.mp (hc.trans_le
    (n7_cross_coordinate_lower (p := p) X Z i j hZj hXj hXi hcross))

end Q484.PackSeven
