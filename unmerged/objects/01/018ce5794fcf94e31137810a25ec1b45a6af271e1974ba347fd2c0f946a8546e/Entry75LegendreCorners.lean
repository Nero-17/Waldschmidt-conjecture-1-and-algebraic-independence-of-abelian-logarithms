import Mathlib
namespace Q484.JointCrystal
noncomputable def entry75EdgeExpr (a b η : ℂ) (H : ℂ → ℂ) (t : ℝ) : ℂ :=
  let z := -a/2 + t*b
  H (z+a) - H z + Complex.log (-(z+a)/z) - η*z
#check Complex.log_neg_eq_log_add_pi_mul_I
#check Complex.log_neg_eq_log_sub_pi_mul_I
#check Complex.arg_neg_eq_arg_sub_pi_of_pos
#check Complex.arg_neg_eq_arg_add_pi_of_im_neg
#check Complex.arg_neg_eq_arg_sub_pi_of_im_pos
#check Complex.arg_neg_iff
#check Complex.arg_pos_iff
#check Complex.div_im
#check Complex.normSq_pos
#check Complex.log_inv
#check Complex.log_neg_eq_log_add_pi_mul_I_of_im_neg
#check Complex.log_neg_eq_log_sub_pi_mul_I_of_im_pos
end Q484.JointCrystal
