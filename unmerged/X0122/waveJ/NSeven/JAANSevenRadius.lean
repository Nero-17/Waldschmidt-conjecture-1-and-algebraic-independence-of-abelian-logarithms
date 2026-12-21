import Mathlib
namespace Q484.AddGauss

theorem jaaNSeven_bilinear_error {V : Type*} [NormedAddCommGroup V]
    [IsUltrametricDist V] (F B : V → V → V) (C r : ℝ) (hC : 0 ≤ C)
    (hleft : ∀ a b x, B (a - b) x = B a x - B b x)
    (hright : ∀ a x y, B a (x - y) = B a x - B a y)
    (hbound : ∀ a x, ‖B a x‖ ≤ C * ‖a‖ * ‖x‖)
    (hdecomp : ∀ a x, ‖a‖ ≤ r → ‖x‖ ≤ r → F a x = a + x + B a x)
    (a b x y : V) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
      C * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖ := by
  rw [hdecomp a x ha hx, hdecomp b y hb hy, add_sub_cancel_left,
    add_sub_cancel_left, show B a x - B b y = B (a - b) x + B b (x - y) by
      rw [hleft, hright]; abel]
  have hxb : ‖x‖ ≤ max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hbb : ‖b‖ ≤ max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hn := mul_nonneg hC ((norm_nonneg x).trans hxb)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (hbound (a - b) x).trans ?_
    rw [mul_right_comm C ‖a - b‖ ‖x‖]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxb hC) (le_max_left _ _) (norm_nonneg _) hn
  · exact (hbound b (x - y)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hbb hC)
      (le_max_right _ _) (norm_nonneg _) hn)

end Q484.AddGauss
