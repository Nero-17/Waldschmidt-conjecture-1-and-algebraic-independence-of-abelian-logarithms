import Q484.HeightFull.TwistExponential
namespace Q484.Height
open NormedSpace
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem twist_log_exists
    (dist : ∀ x : ℚ_[p], ‖x‖ ≤ twistRadius p → ‖exp x - 1‖ = ‖x‖)
    (iso : ∀ x y : ℚ_[p], ‖x‖ ≤ twistRadius p → ‖y‖ ≤ twistRadius p → ‖exp x - exp y‖ = ‖x-y‖)
    (onto : ∀ u : ℚ_[p], ‖u-1‖ ≤ twistRadius p → ∃ x : ℚ_[p], ‖x‖ ≤ twistRadius p ∧ exp x = u) :
    ∃ log : ℚ_[p] → ℚ_[p],
      (∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x) ∧
      (∀ x, ‖x-1‖ ≤ twistRadius p → ‖log x‖ ≤ ‖x-1‖ ∧ exp (log x) = x) := by
  let d := twistOrder p
  have nd : (d : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (twistOrder_pos p).ne'
  have hr : 0 ≤ twistRadius p := by unfold twistRadius; split <;> positivity
  have small (n : ℕ) (x : ℚ_[p]) (h : ‖x‖ ≤ twistRadius p) : ‖(n : ℚ_[p]) * x‖ ≤ twistRadius p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans h
  have ex : ∀ x : ℚ_[p], ‖x‖ = 1 →
      ∃ y : ℚ_[p], ‖y‖ ≤ twistRadius p ∧ exp ((d : ℚ_[p])*y) = x^d := by
    intro x hx
    obtain ⟨hb,h₁⟩ := twist_power_bound x hx
    obtain ⟨z,hz,he⟩ := onto _ (hb.trans (mul_le_of_le_one_left hr h₁))
    refine ⟨z/d,?_,by rw [mul_div_cancel₀ _ nd]; exact he⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr nd),mul_comm,← dist _ hz,he]
    exact hb
  choose f hf using ex
  let log : ℚ_[p] → ℚ_[p] := fun x => if h : ‖x‖ = 1 then f x h else 0
  have same (x y : ℚ_[p]) (h : ‖x‖ = 1) (hy : ‖y‖ ≤ twistRadius p)
      (he : exp ((d : ℚ_[p])*y) = x ^ d) : log x = y := by
    rw [show log x = f x h by simp [log,h]]
    apply mul_left_cancel₀ nd
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← iso _ _ (small d _ (hf x h).1) (small d _ hy),(hf x h).2,he,sub_self,norm_zero]
  refine ⟨log,?_,?_⟩
  · intro x _ n
    by_cases hx : ‖x‖ = 1
    · have h : ‖x^n‖ = 1 := by rw [norm_pow,hx,one_pow]
      rw [show log x = f x hx by simp [log,hx]]
      apply same _ _ h (small n _ (hf x hx).1)
      rw [mul_left_comm,twist_exp_powers _ (small d _ (hf x hx).1),(hf x hx).2,← pow_mul,← pow_mul,mul_comm d]
    by_cases hn : n = 0
    · subst n
      rw [pow_zero,Nat.cast_zero,zero_mul]
      apply same _ _ norm_one (by simpa) (by simp)
    have h : ‖x^n‖ ≠ 1 := by
      rw [norm_pow]
      exact fun he => hx (by
        rcases lt_or_gt_of_ne hx with h | h
        · exact ((pow_lt_one₀ (norm_nonneg _) h hn).ne he).elim
        · exact ((one_lt_pow₀ h hn).ne' he).elim)
    unfold log
    rw [dif_neg h,dif_neg hx,mul_zero]
  · intro x hx
    obtain ⟨z,hz,he⟩ := onto _ hx
    obtain ⟨r,hr',hr₁,_⟩ := twist_radius_inside (p := p)
    have hu : ‖x‖ = 1 := by
      have hs : ‖x-1‖ < ‖(1 : ℚ_[p])‖ := by rw [norm_one]; exact hx.trans_lt (hr'.trans_le hr₁)
      have up := IsUltrametricDist.norm_add_le_max (x-1) 1
      rw [sub_add_cancel,max_eq_right hs.le,norm_one] at up
      refine le_antisymm up ?_
      have low := IsUltrametricDist.norm_add_le_max (-(x-1)) x
      rw [norm_neg,neg_sub,sub_add_cancel] at low
      simpa using (le_max_iff.mp low).resolve_left hs.not_ge
    rw [same x z hu hz (by rw [twist_exp_powers _ hz,he])]
    exact ⟨by rw [← he,dist _ hz],he⟩
#print axioms twist_log_exists
end
end Q484.Height
