import Mathlib
namespace Q484.JointCrystal
noncomputable def entry75EdgeExpr (a b η : ℂ) (H : ℂ → ℂ) (t : ℝ) : ℂ :=
  let z := -a/2 + t*b
  H (z+a) - H z + Complex.log (-(z+a)/z) - η*z

end Q484.JointCrystal
