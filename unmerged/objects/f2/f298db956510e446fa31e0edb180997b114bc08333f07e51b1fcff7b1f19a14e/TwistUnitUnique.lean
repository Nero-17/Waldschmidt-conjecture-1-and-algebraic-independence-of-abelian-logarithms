import Q484.HeightFull.TwistNormalized
namespace Q484.Height
open NormedSpace
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twist_normalized_exists (p : ℕ) [Fact p.Prime] :
    ∃ log : ℚ_[p] → ℚ_[p],
      (∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log (exp y) = y := by
  obtain ⟨log,pow,inv⟩ := twist_log_nonempty p
  refine ⟨log,pow,twistRadius p,?_,?_⟩
  · have h : 0 < p := (Fact.out : p.Prime).pos
    unfold twistRadius
    split <;> positivity
  intro y hy
  have h := twist_exp_dist y hy.le
  obtain ⟨ha,hb⟩ := inv _ (h.trans_le hy.le)
  have e := twist_exp_isometry _ _ (ha.trans (h.trans_le hy.le)) hy.le
  rw [hb,sub_self,norm_zero] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp e.symm)

theorem twist_unit_value (log : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (localInv : ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log (exp y) = y)
    (x : ℚ_[p]) (hx : ‖x‖ = 1) :
    ‖(twistOrder p : ℚ_[p]) * log x‖ ≤ twistRadius p ∧
      exp ((twistOrder p : ℚ_[p]) * log x) = x ^ twistOrder p := by
  obtain ⟨h,h₁⟩ := twist_power_bound x hx
  have hr : 0 ≤ twistRadius p := by unfold twistRadius; split <;> positivity
  have hb := h.trans (mul_le_of_le_one_left hr h₁)
  obtain ⟨he,hi⟩ := twist_log_principal log power localInv _ hb
  rw [← power x (norm_pos_iff.mp (hx.symm ▸ zero_lt_one : 0 < ‖x‖))]
  exact ⟨he.trans hb,hi⟩

theorem twist_unit_additive (log : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (localInv : ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log (exp y) = y)
    (x y : ℚ_[p]) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    log (x*y) = log x + log y := by
  obtain ⟨a,b⟩ := twist_unit_value log power localInv x hx
  obtain ⟨c,d⟩ := twist_unit_value log power localInv y hy
  obtain ⟨e,f⟩ := twist_unit_value log power localInv (x*y) (by rw [norm_mul,hx,hy,one_mul])
  have h := twist_exp_isometry _ _ e ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le a c))
  rw [twist_exp_plus _ _ a c,b,d,f,mul_pow,sub_self,norm_zero] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (twistOrder_pos p).ne' : (twistOrder p : ℚ_[p]) ≠ 0)
  rw [mul_add]
  exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)

theorem twist_unit_unique (log log' : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (power' : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log' (x ^ n) = n * log' x)
    (inv : ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log (exp y) = y)
    (inv' : ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log' (exp y) = y)
    (x : ℚ_[p]) (hx : ‖x‖ = 1) : log x = log' x := by
  obtain ⟨a,b⟩ := twist_unit_value log power inv x hx
  obtain ⟨c,d⟩ := twist_unit_value log' power' inv' x hx
  have h := twist_exp_isometry _ _ a c
  rw [b,d,sub_self,norm_zero] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (twistOrder_pos p).ne')
    (sub_eq_zero.mp (norm_eq_zero.mp h.symm))
#print axioms twist_normalized_exists
#print axioms twist_unit_unique
#print axioms twist_unit_additive
end
end Q484.Height
