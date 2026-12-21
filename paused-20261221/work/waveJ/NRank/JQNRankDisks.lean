import Mathlib

namespace Q484.JQNRankDisks

variable {V : Type*} (good : V → Prop) [DecidablePred good]
  (scale radius β γ : ℝ)

noncomputable def logRadius (v : V) : ℝ :=
  if good v then scale * radius ^ (β + γ + 2) else -(scale * radius ^ β)

noncomputable def discRadius (v : V) : ℝ :=
  (2 : ℝ) ^ logRadius good scale radius β γ v

theorem fw_radius (v : V) :
    0 < discRadius good scale radius β γ v ∧
      Real.logb 2 (discRadius good scale radius β γ v) =
        (if good v then scale * radius ^ (β + γ + 2) else -(scale * radius ^ β)) := by
  constructor
  · unfold discRadius
    positivity
  · unfold discRadius logRadius
    rw [Real.logb, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    exact mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos (by norm_num)))

theorem paired_discs {E : Type*} (place : E → V) (partner : E → E)
    (same : ∀ e, place (partner e) = place e)
    (value : E → ℂ) (conjugate : ∀ e, value (partner e) = star (value e))
    (e : E) :
    ‖value (partner e)‖ ≤ discRadius good scale radius β γ (place (partner e)) ↔
      ‖value e‖ ≤ discRadius good scale radius β γ (place e) := by
  rw [same, conjugate, norm_star]

theorem extend_representatives {E : Type*} (place : E → V) (partner : E → E)
    (same : ∀ e, place (partner e) = place e)
    (value : E → ℂ) (conjugate : ∀ e, value (partner e) = star (value e))
    (representatives : Set E)
    (covers : ∀ e, e ∈ representatives ∨ partner e ∈ representatives)
    (bound : ∀ e ∈ representatives, ‖value e‖ ≤ discRadius good scale radius β γ (place e)) :
    ∀ e, (good (place e) → ‖value e‖ ≤ (2 : ℝ) ^ (scale * radius ^ (β + γ + 2))) ∧
      (¬good (place e) → ‖value e‖ ≤ (2 : ℝ) ^ (-(scale * radius ^ β))) := by
  intro e
  have h : ‖value e‖ ≤ discRadius good scale radius β γ (place e) := by
    rcases covers e with he | he
    · exact bound e he
    · exact (paired_discs good scale radius β γ place partner same value conjugate e).mp
        (bound _ he)
  constructor <;> intro hg <;> simpa [discRadius, logRadius, hg] using h

end Q484.JQNRankDisks
