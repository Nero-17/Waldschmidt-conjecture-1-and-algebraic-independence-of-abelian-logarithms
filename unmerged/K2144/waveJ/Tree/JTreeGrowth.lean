import Q484.Unnumbered20.FWScaleNext

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping Filter Asymptotics Real

theorem fw_subpower_growth {κ : Type} [Fintype κ] [DecidableEq κ]
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {z H : ι → ℤ}
    (p : ∀ i, SmallNode κ (m i) (z i) (H i)) {D : ι → ℝ}
    (hD : ∀ᶠ i in l, 1 < D i)
    (hd : ∀ᶠ i in l, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ))
    (hm : ∀ᶠ i in l, ((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index ≤ m i)
    (hB : (fun i => log ((p i).B : ℝ)) =o[l] (fun i => log (D i)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ e : ℕ, e ≤ 9 →
      1 ≤ ((p i).B : ℝ)^e ∧ ((p i).B : ℝ)^e ≤ (m i : ℝ) ^ ε := by
  filter_upwards [hD, hd, hm, hB.bound (show 0 < ε / 9 by positivity)]
    with i hi hidx hmod hb
  have hp : 0 < D i := zero_lt_one.trans hi
  have hdm : D i ≤ (m i : ℝ) := hidx.trans (by exact_mod_cast hmod)
  have hpos : 1 ≤ ((p i).B : ℝ) := by exact_mod_cast (p i).pos
  change ‖log ((p i).B : ℝ)‖ ≤ ε / 9 * ‖log (D i)‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hi)] at hb
  intro e he
  refine ⟨one_le_pow₀ hpos, (pow_le_pow_right₀ hpos he).trans ?_⟩
  apply (Real.log_le_log_iff (pow_pos (zero_lt_one.trans_le hpos) 9)
    (Real.rpow_pos_of_pos (hp.trans_le hdm) ε)).mp
  rw [Real.log_pow, Real.log_rpow (hp.trans_le hdm)]
  push_cast
  calc
    _ ≤ (9 : ℝ) * (ε / 9 * log (D i)) := by
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (by norm_num)
    _ = ε * log (D i) := by ring
    _ ≤ ε * log (m i : ℝ) := mul_le_mul_of_nonneg_left
      (Real.log_le_log hp hdm) hε.le

#print axioms fw_subpower_growth
end Q484.Unnumbered20
