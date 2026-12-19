import Q484.HeightDisk.ChartUnique

namespace Q484.HeightDisk
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem affineUnique (E : WeierstrassCurve K) (t x y x' y' : K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (h : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
    (h' : y'^2 + E.a₁*x'*y' + E.a₃*y' = x'^3 + E.a₂*x'^2 + E.a₄*x' + E.a₆)
    (hx : t = -x/y) (hx' : t = -x'/y') (ht : ‖t‖ < 1)
    (hw : ‖(-1 : K)/y‖ < 1) (hw' : ‖(-1 : K)/y'‖ < 1)
    (hy : y ≠ 0) (hy' : y' ≠ 0) : x = x' ∧ y = y' := by
  have chart (a b : K) (hb : b ≠ 0) (ha : t = -a/b)
      (he : b^2 + E.a₁*a*b + E.a₃*b = a^3 + E.a₂*a^2 + E.a₄*a + E.a₆) :
      -1/b = t^3 + E.a₁*t*(-1/b) + E.a₂*t^2*(-1/b) + E.a₃*(-1/b)^2 +
        E.a₄*t*(-1/b)^2 + E.a₆*(-1/b)^3 := by
    rw [ha]
    field_simp
    linear_combination -he
  have eq := chartUnique E t (-1/y) (-1/y') h1 h2 h3 h4 h6 ht hw hw'
    (chart x y hy hx h) (chart x' y' hy' hx' h')
  have ey : y = y' := by simpa [div_eq_mul_inv] using eq
  subst y'
  exact ⟨neg_injective ((div_left_inj' hy).mp (hx.symm.trans hx')), rfl⟩

#print axioms affineUnique
end Q484.HeightDisk
