import JWNSevenRadius

namespace Q484.AddGauss

theorem jafNSeven_separation_radius {V E : Type*}
    [NormedAddCommGroup V] [IsUltrametricDist V] [NormedAddCommGroup E]
    (f : V → E) (C R c : ℝ) (hC : 0 ≤ C) (hR : 0 < R) (hc : 0 < c)
    (hf : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖f x - f y‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖) :
    ∃ s : ℝ, s = min (min R 1 / 2) (c / (C + 1)) ∧ 0 < s ∧ s < R ∧
      ∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → ‖f x - f y‖ < c := by
  obtain ⟨s, hs, hp, hlt, hsmall⟩ :=
    n7_choose_multiple_radius C (min R 1) c hC (lt_min hR one_pos) hc
  have hsr : s < R := hlt.trans_le (min_le_left _ _)
  have hs1 : s < 1 := hlt.trans_le (min_le_right _ _)
  refine ⟨s, hs, hp, hsr, ?_⟩
  intro x y hx hy
  have hd : ‖x - y‖ ≤ s := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hx (by simpa using hy))
  refine (hf x y (hx.trans hsr.le) (hy.trans hsr.le)).trans_lt ?_
  have hm := (norm_nonneg x).trans (le_max_left ‖x‖ ‖y‖)
  exact (mul_le_of_le_one_right (mul_nonneg hC hm) (hd.trans hs1.le)).trans_lt
    ((mul_le_mul_of_nonneg_left (max_le hx hy) hC).trans_lt hsmall)

end Q484.AddGauss
