import Q484.Mixed.ExpRadius

namespace Q484.Mixed

theorem torusJetWeight_bound {L : Type} [NontriviallyNormedField L] [CharZero L]
    [IsUltrametricDist L] {p d J : ℕ} (hp : p.Prime) (hsmall : ‖(p : L)‖ < 1)
    {r B : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hrp : r ^ (p - 1) ≤ ‖(p : L)‖)
    (hB : 1 ≤ B) (w : Fin d → L) (hw : ∀ i, ‖w i‖ ≤ B * r)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    ‖∏ i, ((w i) ^ k i / ((k i).factorial : L))‖ ≤ B ^ J := by
  have hB₀ := zero_le_one.trans hB
  rw [norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ hB hk)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  have hf := factorial_norm_ge_pow hp hsmall hr.le hr1 hrp (k i)
  rw [norm_div, norm_pow, div_le_iff₀ ((pow_pos hr _).trans_le hf)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hw i) (k i)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hf (pow_nonneg hB₀ _)

end Q484.Mixed
