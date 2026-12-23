import Mathlib

namespace Q484.PackSeven

/- N6Jet: at the chart transfer after n6MeanActualApproximation substitute
the resulting local and global bounds for A and B. Supply the scaled bound
hB on the actual section to use L = max a b + 4 in n6FactoredJetOperator.
The scale hypothesis bL must still be proved for this choice. -/
theorem n6MeanDyadicCostScaled {A B η : ℝ} {a b M : ℕ}
    (hη : 0 < η) (hA : A ≤ (2 : ℝ)^a)
    (hB : B ≤ (2 : ℝ)^b * (4*η)^M) :
    5*A + 4*B/(4*η)^M ≤ (2 : ℝ)^(max a b + 4) := by
  have ha : A ≤ (2 : ℝ)^(max a b) :=
    hA.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  have hb : B / (4*η)^M ≤ (2 : ℝ)^(max a b) :=
    ((div_le_iff₀ (by positivity : 0 < (4*η)^M)).mpr hB).trans
      (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  rw [mul_div_assoc, pow_add]
  linarith only [ha, hb, show 0 ≤ (2 : ℝ)^(max a b) by positivity]

/- The separate inverse estimate incurs e*M. This may exceed bL, so the
actual ratio cost requires an independent estimate at the paper scale. -/
theorem n6MeanDyadicCost {A B η : ℝ} {a b e M : ℕ}
    (hη : 0 < η) (hA : A ≤ (2 : ℝ)^a) (hB : B ≤ (2 : ℝ)^b)
    (he : (4*η)⁻¹ ≤ (2 : ℝ)^e) :
    5*A + 4*B/(4*η)^M ≤ (2 : ℝ)^(max a (b+e*M) + 4) := by
  apply n6MeanDyadicCostScaled hη hA
  apply (div_le_iff₀ (by positivity : 0 < (4*η)^M)).mp
  rw [div_eq_mul_inv, ← inv_pow, pow_add, pow_mul]
  exact mul_le_mul hB (pow_le_pow_left₀ (by positivity) he M)
    (by positivity) (by positivity)

#print axioms n6MeanDyadicCostScaled
#print axioms n6MeanDyadicCost
end Q484.PackSeven
