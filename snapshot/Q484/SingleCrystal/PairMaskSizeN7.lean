import Q484.SingleCrystal.PairMaskSumN6

namespace Q484.HeightGrid

theorem pairMaskSizeN7 {W B G : Type} [Fintype W]
    (rows : B → Finset G) {R : ℝ} {a A count : ℕ}
    (hR : 1 ≤ R) (hc : 2 * (count:ℝ) ≤ R)
    (hw : (Fintype.card W:ℝ) ≤ R^a) (ha : a + 30 ≤ A)
    (hblock : ∀ b, R^(A+2) ≤ ((rows b).card:ℝ)) :
    ∀ b, 2 * ((Fintype.card W:ℝ) * (count:ℝ)) * R^31 ≤ ((rows b).card:ℝ) := by
  intro b
  have hp : 0 ≤ R := zero_le_one.trans hR
  calc
    _ = (Fintype.card W:ℝ) * (2 * (count:ℝ)) * R^31 := by ring
    _ ≤ R^a * R * R^31 := by gcongr
    _ = R^(a+1+31) := by rw [pow_add R (a+1), pow_succ R a]
    _ ≤ R^(A+2) := pow_le_pow_right₀ hR (by omega)
    _ ≤ _ := hblock b

#print axioms pairMaskSizeN7
end Q484.HeightGrid
