import Q484.HeightFull.TwistUnitUnique
namespace Q484.Height
open NormedSpace
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def twistGlobal (log : ℚ_[p] → ℚ_[p]) (x : ℚ_[p]) :=
  log (x / (p : ℚ_[p]) ^ x.valuation)

private theorem twist_norm_part {x : ℚ_[p]} (hx : x ≠ 0) :
    ‖x / (p : ℚ_[p]) ^ x.valuation‖ = 1 := by
  rw [norm_div,norm_zpow,Padic.norm_p,inv_zpow,← zpow_neg,
    ← Padic.norm_eq_zpow_neg_valuation hx,div_self (norm_ne_zero_iff.mpr hx)]

theorem twistGlobal_eval (log : ℚ_[p] → ℚ_[p]) (x : ℚ_[p]) (z : ℤ) (u : ℚ_[p])
    (hu : ‖u‖ = 1) (h : x = (p : ℚ_[p]) ^ z * u) : twistGlobal log x = log u := by
  have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have hn : x ≠ 0 := by
    rw [h]
    exact mul_ne_zero (zpow_ne_zero _ hp) (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))
  have e := congrArg (fun y : ℚ_[p] => Real.log ‖y‖)
    ((mul_div_cancel₀ x (zpow_ne_zero x.valuation hp)).trans h)
  simp only [norm_mul, norm_zpow, twist_norm_part hn, hu, mul_one, Real.log_zpow] at e
  have hz : x.valuation = z := by
    exact_mod_cast mul_right_cancel₀ (Real.log_neg (norm_pos_iff.mpr hp) Padic.norm_p_lt_one).ne e
  unfold twistGlobal
  rw [hz,h,mul_div_cancel_left₀ _ (zpow_ne_zero _ hp)]

theorem twistGlobal_properties (log : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (localInv : ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log (exp y) = y) :
    twistGlobal log p = 0 ∧
    (∀ x : ℚ_[p], ‖x‖ = 1 → twistGlobal log x = log x) ∧
    (∀ x y : ℚ_[p], x ≠ 0 → y ≠ 0 → twistGlobal log (x*y) = twistGlobal log x + twistGlobal log y) ∧
    (∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, twistGlobal log (x ^ n) = n * twistGlobal log x) ∧
    ∀ y : ℚ_[p], ‖y‖ ≤ twistRadius p → twistGlobal log (exp y) = y := by
  have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have one : log 1 = 0 := by simpa using power 1 one_ne_zero 0
  have unit (x : ℚ_[p]) (hx : ‖x‖ = 1) := twistGlobal_eval log x 0 x hx (by simp)
  have mul (x y : ℚ_[p]) (hx : x ≠ 0) (hy : y ≠ 0) :
      twistGlobal log (x*y) = twistGlobal log x + twistGlobal log y := by
    refine (twistGlobal_eval log (x*y) (x.valuation+y.valuation) _
      (by rw [norm_mul,twist_norm_part hx,twist_norm_part hy,one_mul]) ?_).trans
      (twist_unit_additive log power localInv _ _ (twist_norm_part hx) (twist_norm_part hy))
    rw [zpow_add₀ hp,mul_mul_mul_comm,mul_div_cancel₀ _ (zpow_ne_zero _ hp),
      mul_div_cancel₀ _ (zpow_ne_zero _ hp)]
  refine ⟨(twistGlobal_eval log _ 1 1 norm_one (by simp)).trans one,unit,mul,?_,?_⟩
  · intro x hx n
    induction n with
    | zero => rw [pow_zero,unit _ norm_one,one,Nat.cast_zero,zero_mul]
    | succ n ih => rw [pow_succ,mul _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]
  intro y hy
  have h := twist_exp_dist y hy
  obtain ⟨r,hr,hr1,_⟩ := twist_radius_inside (p := p)
  have ht : ‖exp y - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [norm_one,h]
    exact (hy.trans_lt hr).trans_le hr1
  have hu : ‖exp y‖ = 1 := by
    simpa using (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne).trans (max_eq_right ht.le)
  rw [unit _ hu]
  obtain ⟨ha,hb⟩ := twist_log_principal log power localInv _ (h.trans_le hy)
  have e := twist_exp_isometry _ _ (ha.trans (h.trans_le hy)) hy
  rw [hb,sub_self,norm_zero] at e
  exact sub_eq_zero.mp (norm_eq_zero.mp e.symm)

#print axioms twistGlobal_properties
end
end Q484.Height
