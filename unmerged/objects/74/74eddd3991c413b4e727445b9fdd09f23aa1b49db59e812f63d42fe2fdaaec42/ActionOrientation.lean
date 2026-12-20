import Q484.HeightFull.TwistValue

namespace Q484.Height

/-- With the ordered periods (2ω₃, 2ω₁), the Legendre determinant used
in the archimedean chart has the sign required by the marked action. -/
theorem action_oriented_of_det {Λ quasi : ℤ × ℤ →+ ℂ}
    (hΩ : (twistPeriods Λ quasi).det = twistTau) :
    Λ (1,0) * quasi (0,1) - Λ (0,1) * quasi (1,0) = 2 * Real.pi * Complex.I := by
  rw [Matrix.det_fin_two] at hΩ
  exact hΩ

#print axioms action_oriented_of_det
end Q484.Height
