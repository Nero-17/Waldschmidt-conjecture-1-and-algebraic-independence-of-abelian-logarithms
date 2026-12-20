import Q484.Quant.Budget

open Filter Asymptotics
namespace Q484.Unnumbered

theorem common_length_bound {w : ℕ} {length : Fin w → ℝ} {C volume : ℝ}
    (hone : ∀ i, 1 ≤ length i) (hprod : ∏ i, length i ≤ C * volume)
    (j : Fin w) : length j ≤ C * volume := by
  apply le_trans _ hprod
  have hp (i : Fin w) : 0 < length i := zero_lt_one.trans_le (hone i)
  apply (Real.log_le_log_iff (hp j) (Finset.prod_pos fun i _ => hp i)).mp
  rw [Real.log_prod (fun i _ => (hp i).ne')]
  exact Finset.single_le_sum (f := fun i => Real.log (length i))
    (fun i _ => Real.log_nonneg (hone i)) (Finset.mem_univ j)

theorem common_first_test {ι : Type*} {l : Filter ι} {w : ℕ}
    {length : ι → Fin w → ℝ} {C : ℝ} {volume logD : ι → ℝ}
    (hc : 0 < C) (hd : Tendsto logD l atTop)
    (hv : (fun i => Real.log (volume i)) =o[l] logD)
    (hone : ∀ᶠ i in l, ∀ j, 1 ≤ length i j)
    (hprod : ∀ᶠ i in l, ∏ j, length i j ≤ C * volume i)
    (j : ι → Fin w) :
    (fun i => Real.log (length i (j i) ^ w)) =o[l] logD := by
  have hconst : (fun _ : ι => Real.log C) =o[l] logD :=
    isLittleO_const_left.mpr (Or.inr (tendsto_atTop_mono (fun i => by rw [Real.norm_eq_abs]; exact le_abs_self _) hd))
  have hb := (hconst.add hv).const_mul_left (w : ℝ)
  rw [isLittleO_iff]
  intro ε he
  filter_upwards [hone, hprod, hb.bound he] with i h1 h2 h3
  have hp : 0 < ∏ k, length i k :=
    Finset.prod_pos fun k _ => zero_lt_one.trans_le (h1 k)
  have hm := hp.trans_le h2
  have hvol : volume i ≠ 0 := fun h => by simp [h] at hm
  refine le_trans ?_ h3
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (Real.log_nonneg (one_le_pow₀ (h1 (j i))))]
  apply le_trans _ (le_abs_self _)
  refine (Q484.Quant.common_side_log _ h1 (j i)).trans ?_
  rw [← Real.log_mul hc.ne' hvol]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp h2) (by positivity)

end Q484.Unnumbered

