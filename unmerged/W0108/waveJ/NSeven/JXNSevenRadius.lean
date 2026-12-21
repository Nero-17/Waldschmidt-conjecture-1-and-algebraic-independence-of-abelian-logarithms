import JTNSevenDomain

namespace Q484.Main
variable {L V : Type*} [NontriviallyNormedField L] [NormedAddCommGroup V]
    [NormedSpace L V] [IsUltrametricDist V]
    {f : V → V} {q : L} {C r : ℝ}

theorem jxNSeven_exact_scale (hC : 0 ≤ C) (hr : C * r < ‖q‖)
    (hf : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(f x - q • x) - (f y - q • y)‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖)
    {x y : V} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖f x - f y‖ = ‖q‖ * ‖x - y‖ := by
  by_cases h : x = y
  · simp [h]
  have hp : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have he : ‖(f x - f y) - q • (x - y)‖ < ‖q • (x - y)‖ := by
    rw [norm_smul, smul_sub, show f x - f y - (q • x - q • y) =
      (f x - q • x) - (f y - q • y) by abel]
    exact (hf x y hx hy).trans_lt (mul_lt_mul_of_pos_right
      ((mul_le_mul_of_nonneg_left (max_le hx hy) hC).trans_lt hr) hp)
  rw [← norm_smul]
  apply le_antisymm
  · exact (calc
      _ = ‖(f x - f y - q • (x - y)) + q • (x - y)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he.le le_rfl))
  · by_contra! hlt
    have ht := (IsUltrametricDist.norm_add_le_max
      (-(f x - f y - q • (x - y))) (f x - f y)).trans_lt
      (max_lt (by rw [norm_neg]; exact he) hlt)
    rw [show -(f x - f y - q • (x - y)) + (f x - f y) = q • (x - y) by abel] at ht
    exact (lt_irrefl _) ht

theorem jxNSeven_iterate_scale (hC : 0 ≤ C) (hr : C * r < ‖q‖)
    (hq : ‖q‖ < 1) (h0 : f 0 = 0)
    (hf : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖(f x - q • x) - (f y - q • y)‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖)
    {x y : V} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖f^[n] x - f^[n] y‖ = ‖q‖ ^ n * ‖x - y‖ := by
  have hquad (z : V) (hz : ‖z‖ ≤ r) : ‖f z - q • z‖ ≤ C * ‖z‖ ^ 2 := by
    have hz0 : ‖(0 : V)‖ ≤ r := by rw [norm_zero]; exact (norm_nonneg z).trans hz
    simpa [h0, max_eq_left (norm_nonneg z), sq, mul_assoc] using hf z 0 hz hz0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      jxNSeven_exact_scale hC hr hf (jtNSeven_iterate_bound hC hr hq hquad hx n).2
        (jtNSeven_iterate_bound hC hr hq hquad hy n).2, ih, pow_succ', mul_assoc]

end Q484.Main
