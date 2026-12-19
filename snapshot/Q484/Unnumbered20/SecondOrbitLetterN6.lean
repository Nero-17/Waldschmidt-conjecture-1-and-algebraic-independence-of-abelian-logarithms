import Q484.ExtensionsFull.WaveReceive

namespace Q484.Unnumbered20

/-- A common denominator for the evaluated letter and a bounded remainder
give the two local estimates on the same entry and at the same point. -/
theorem secondOrbitLetterN6 {F K V : Type} [Field F] [NormedField K]
    [IsUltrametricDist K] (ι : F →+* K) (x : V → K)
    (a : F) (p : MvPolynomial V F) (b ε : ℝ)
    (hb : 1 ≤ b) (he : ε ≤ 1)
    (d r z : K) (hd : d ≠ 0) (hdb : 1 ≤ b * ‖d‖)
    (hp : ‖MvPolynomial.eval x (MvPolynomial.map ι p) * d‖ ≤ 1)
    (hr : ‖r‖ ≤ ε * ‖d‖) (hz : ‖z‖ ≤ 1)
    (h : ι a * d = MvPolynomial.eval x (MvPolynomial.map ι p) * d + r * z) :
    ‖ι a‖ ≤ b ∧ ‖ι a - MvPolynomial.eval x (MvPolynomial.map ι p)‖ ≤ ε := by
  let y := MvPolynomial.eval x (MvPolynomial.map ι p)
  have hy : ‖y‖ ≤ b := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hd)
    rw [← norm_mul]
    exact hp.trans hdb
  have herr : ‖ι a - y‖ ≤ ε := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hd)
    rw [← norm_mul, sub_mul, h]
    change ‖y * d + r * z - y * d‖ ≤ ε * ‖d‖
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg r) hz).trans hr
  refine ⟨?_, herr⟩
  calc
    ‖ι a‖ = ‖ι a - y + y‖ := by rw [sub_add_cancel]
    _ ≤ max ‖ι a - y‖ ‖y‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ b := max_le (herr.trans (he.trans hb)) hy

#print axioms secondOrbitLetterN6
end Q484.Unnumbered20
