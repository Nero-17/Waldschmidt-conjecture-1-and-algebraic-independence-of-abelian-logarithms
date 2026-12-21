import Mathlib

namespace Q484.AddGauss

theorem jabNSeven_variable_quadratic {V E : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup E] [IsUltrametricDist E]
    (B : V → V → V → E) (C D r : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : ∀ z u v w, B z (u - v) w = B z u w - B z v w)
    (hr : ∀ z u v w, B z u (v - w) = B z u v - B z u w)
    (hb : ∀ z, ‖z‖ ≤ r → ∀ u v, ‖B z u v‖ ≤ C * ‖u‖ * ‖v‖)
    (hd : ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r → ∀ u v,
      ‖B z u v - B w u v‖ ≤ D * ‖z - w‖ * ‖u‖ * ‖v‖)
    (z w : V) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖B z z z - B w w w‖ ≤ max C (D * r) * max ‖z‖ ‖w‖ * ‖z - w‖ := by
  have hzm := le_max_left ‖z‖ ‖w‖
  have hwm := le_max_right ‖z‖ ‖w‖
  have hc := le_max_left C (D * r)
  have hn := hC.trans hc
  rw [show B z z z - B w w w =
    (B z (z - w) z + B z w (z - w)) + (B z w w - B w w w) by
      rw [hl, hr]; abel]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine (hb z hz (z - w) z).trans ?_
      rw [mul_right_comm C ‖z - w‖ ‖z‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hc hzm (norm_nonneg _) hn) (norm_nonneg _)
    · exact (hb z hz w (z - w)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hc hwm (norm_nonneg _) hn) (norm_nonneg _))
  · refine (hd z w hz hw w w).trans ?_
    rw [show D * ‖z - w‖ * ‖w‖ * ‖w‖ =
      D * ‖w‖ * ‖w‖ * ‖z - w‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      ((mul_le_mul_of_nonneg_left hw hD).trans (le_max_right _ _))
      hwm (norm_nonneg _) hn) (norm_nonneg _)

theorem jabNSeven_group_pair {V : Type*} [NormedAddCommGroup V]
    [IsUltrametricDist V] (F : V → V → V)
    (B : (V × V) → (V × V) → (V × V) → V)
    (C D r : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : ∀ z u v w, B z (u - v) w = B z u w - B z v w)
    (hr : ∀ z u v w, B z u (v - w) = B z u v - B z u w)
    (hb : ∀ z, ‖z‖ ≤ r → ∀ u v, ‖B z u v‖ ≤ C * ‖u‖ * ‖v‖)
    (hd : ∀ z w, ‖z‖ ≤ r → ‖w‖ ≤ r → ∀ u v,
      ‖B z u v - B w u v‖ ≤ D * ‖z - w‖ * ‖u‖ * ‖v‖)
    (hF : ∀ a x, ‖a‖ ≤ r → ‖x‖ ≤ r → F a x - (a + x) = B (a,x) (a,x) (a,x))
    (a b x y : V) (ha : ‖a‖ ≤ r) (hb' : ‖b‖ ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(F a x - (a + x)) - (F b y - (b + y))‖ ≤
      max C (D * r) * max (max ‖a‖ ‖x‖) (max ‖b‖ ‖y‖) * max ‖a - b‖ ‖x - y‖ := by
  rw [hF a x ha hx, hF b y hb' hy]
  exact jabNSeven_variable_quadratic B C D r hC hD hl hr hb hd
    (a,x) (b,y) (max_le ha hx) (max_le hb' hy)

end Q484.AddGauss
