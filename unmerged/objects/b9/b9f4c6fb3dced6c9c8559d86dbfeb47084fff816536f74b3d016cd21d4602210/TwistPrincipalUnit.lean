import Mathlib
import Q484.HeightFull.PadicUnitPower
namespace Q484.Height
noncomputable section
def twistOrder (p : ℕ) := if p = 2 then 2 else p - 1
def twistRadius (p : ℕ) : ℝ := if p = 2 then 1 / 4 else 1 / (p : ℝ)

theorem twistOrder_pos (p : ℕ) [Fact p.Prime] : 0 < twistOrder p := by
  have h := (Fact.out : p.Prime).two_le
  unfold twistOrder
  split <;> omega

theorem twist_power_bound {p : ℕ} [Fact p.Prime] (U : ℚ_[p]) (hu : ‖U‖ = 1) :
    ‖U ^ twistOrder p - 1‖ ≤ ‖(twistOrder p : ℚ_[p])‖ * twistRadius p ∧
    ‖(twistOrder p : ℚ_[p])‖ ≤ 1 := by
  by_cases h : p = 2
  · subst p
    have h₂ := Padic.norm_p (p := 2)
    norm_num at h₂
    norm_num [twistOrder, twistRadius,h₂]
    linarith [padicUnitPower_two U hu]
  have hp := (Fact.out : p.Prime).two_le
  have hn : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hh : ‖((p-1 : ℕ) : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)
  simpa [twistOrder,twistRadius,h,hh] using padicUnitPower U hu

/-- Only the inverse and isometry on the principal-unit ball are needed. -/
theorem twist_principal_unit {p : ℕ} [Fact p.Prime]
    (log exp : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (principal : ∀ x, ‖x-1‖ ≤ twistRadius p → ‖log x‖ ≤ ‖x-1‖ ∧ exp (log x) = x)
    (powers : ∀ x, ‖x‖ ≤ twistRadius p → ∀ n : ℕ, exp (n*x) = exp x ^ n)
    (plus : ∀ x y, ‖x‖ ≤ twistRadius p → ‖y‖ ≤ twistRadius p → exp (x+y) = exp x * exp y)
    (U : ℚ_[p]) (hu : ‖U‖ = 1) (tq : ℚ_[p]) (ht : ‖tq‖ ≤ twistRadius p) :
    ‖log U + tq‖ ≤ twistRadius p ∧
    ∃ ω : ℚ_[p], ω ^ twistOrder p = 1 ∧ (U / ω) * exp tq = exp (log U + tq) := by
  have hU : U ≠ 0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one : 0 < ‖U‖)
  obtain ⟨h,h₁⟩ := twist_power_bound U hu
  have hr : 0 ≤ twistRadius p := by unfold twistRadius; split <;> positivity
  obtain ⟨hh,hx⟩ := principal _ (h.trans (mul_le_of_le_one_left hr h₁))
  rw [power _ hU,norm_mul] at hh
  have hpos : 0 < ‖(twistOrder p : ℚ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (twistOrder_pos p).ne')
  have hl := le_of_mul_le_mul_left (hh.trans h) hpos
  rw [power _ hU,powers _ hl] at hx
  have he : exp (log U) ≠ 0 := fun e => by
    rw [e,zero_pow (twistOrder_pos p).ne'] at hx
    exact pow_ne_zero _ hU hx.symm
  refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hl ht), U / exp (log U), ?_, ?_⟩
  · rw [div_pow,hx,div_self (pow_ne_zero _ hU)]
  · rw [plus _ _ hl ht]
    field_simp

#print axioms twist_principal_unit
end
end Q484.Height
