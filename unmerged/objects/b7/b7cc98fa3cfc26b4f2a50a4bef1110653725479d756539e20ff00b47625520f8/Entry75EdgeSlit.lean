import Mathlib
namespace Q484.JointCrystal

theorem entry75EdgeSwap (a b : ℂ) (orient : (a/b).im ≠ 0) : (b/a).im ≠ 0 := by
  rw [← inv_div, Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr orient) (Complex.normSq_pos.mpr (by
    intro h
    exact orient (by rw [h]; simp))).ne'

theorem entry75EdgeSlit (a b : ℂ) (orient : (a/b).im ≠ 0) (t : ℝ) :
    let z := -a/2 + t*b
    z ≠ 0 ∧ z+a ≠ 0 ∧ -(z+a)/z ∈ Complex.slitPlane := by
  let z := -a/2 + t*b
  change z ≠ 0 ∧ z+a ≠ 0 ∧ -(z+a)/z ∈ Complex.slitPlane
  have hb : b ≠ 0 := by
    rintro rfl
    simp at orient
  have h₁ : (z/b).im = -(a/b).im / 2 := by
    rw [show z/b = -(a/b)/2 + t by unfold z; field_simp]
    simp [Complex.div_im]
  have h₂ : ((z+a)/b).im = (a/b).im / 2 := by
    rw [add_div, Complex.add_im, h₁]
    ring
  have nz : (z/b).im ≠ 0 := h₁.symm ▸ div_ne_zero (neg_ne_zero.mpr orient) two_ne_zero
  have hz : z ≠ 0 := fun h => nz (by simp [h])
  refine ⟨hz, fun h => (div_ne_zero orient two_ne_zero) (by rw [← h₂, h]; simp), ?_⟩
  change 0 < (-(z+a)/z).re ∨ (-(z+a)/z).im ≠ 0
  by_cases hr : (-(z+a)/z).im = 0
  · left
    have he := congrArg Complex.im (show (-(z+a)/z)*(z/b) = -((z+a)/b) by
      field_simp)
    rw [Complex.mul_im, hr, zero_mul, add_zero, Complex.neg_im, h₂] at he
    have eq : (-(z+a)/z).re = 1 := mul_right_cancel₀ nz (by rw [he, one_mul,h₁]; ring)
    rw [eq]
    exact zero_lt_one
  · exact Or.inr hr

#print axioms entry75EdgeSwap
#print axioms entry75EdgeSlit
end Q484.JointCrystal
