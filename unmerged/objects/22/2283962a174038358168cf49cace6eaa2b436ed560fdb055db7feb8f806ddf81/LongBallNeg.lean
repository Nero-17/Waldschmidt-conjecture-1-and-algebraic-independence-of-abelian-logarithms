import Mathlib
namespace Q484.Height
open IsUltrametricDist
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
theorem longBallNeg (E : WeierstrassCurve K)
    (h1 : ‖E.a₁‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x y : K)
    (hy : y ≠ 0) (hz : ‖x/y‖ ≤ r) (hw : ‖1/y‖ ≤ r^3) :
    let Y := E.toAffine.negY x y
    Y ≠ 0 ∧ ‖1/Y‖ ≤ r^3 ∧ ‖x/Y+x/y‖ ≤ r^2 := by
  let t := E.a₁*(x/y)+E.a₃*(1/y)
  have ht : ‖t‖ ≤ r := by
    apply (norm_add_le_max _ _).trans
    rw [norm_mul,norm_mul]
    exact max_le ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hz)
      ((mul_le_of_le_one_left (norm_nonneg _) h3).trans
        (hw.trans (pow_le_of_le_one hr hr1.le (by decide))))
  have unit : ‖1+t‖ = 1 := by
    have ne : ‖(1 : K)‖ ≠ ‖t‖ := by rw [norm_one]; exact (ht.trans_lt hr1).ne'
    rw [norm_add_eq_max_of_norm_ne_norm ne,norm_one,max_eq_left (ht.trans hr1.le)]
  have nz : 1+t ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have eq : E.toAffine.negY x y = -(y*(1+t)) := by
    unfold WeierstrassCurve.Affine.negY t
    field_simp
    <;> ring
  dsimp only
  rw [eq]
  refine ⟨neg_ne_zero.mpr (mul_ne_zero hy nz),?_,?_⟩
  · rw [norm_div,norm_neg,norm_mul,unit,mul_one,← norm_div]
    exact hw
  · have e : x / -(y*(1+t)) + x/y = (x/y)*t/(1+t) := by
      field_simp
      <;> ring
    rw [e,norm_div,unit,div_one,norm_mul,pow_two]
    exact mul_le_mul hz ht (norm_nonneg _) hr
#print axioms longBallNeg
end Q484.Height
