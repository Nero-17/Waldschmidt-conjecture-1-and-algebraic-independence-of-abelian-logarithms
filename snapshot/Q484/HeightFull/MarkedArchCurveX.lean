import Q484.HeightFull.MarkedArchAvoid
import Q484.HeightComplex.ChartSigma
import Q484.HeightComplex.PeriodDomain
namespace Q484.HeightFull
open Q484.Height Q484.HeightComplex
set_option maxHeartbeats 1300000
variable {T : Type} [AddCommGroup T] {Λ quasi : ℤ × ℤ →+ ℂ}

theorem markedArchCurveX (π : ℂ →+ T) (K : Set ℂ) (hK : IsCompact K)
    (cover : ∀ t, ∃ z ∈ K, π z = t) (S U : ℂ → ℂ)
    (h : SigmaPeriods S Λ quasi) (hu : Continuous U) (hz : ∀ z, S z = 0 → π z = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {B : Type} [AddCommGroup B] (emb : B →+ T) (x : B → ℂ),
      (∀ b z, b ≠ 0 → π z = emb b → S z ≠ 0 → x b = U z / S z ^ 2) →
      ∀ {ε : ℝ}, 0 < ε → ∀ b, archAway π emb ε b → ‖x b‖ ≤ C / ε ^ 2 := by
  obtain ⟨A,hA,ba⟩ := chart_simple_quotient K hK U S hu h.diff (fun p _ => h.simple p)
  obtain ⟨D,hD,bd⟩ := chart_simple_quotient K hK (fun _ => 1) S continuous_const h.diff
    (fun p _ => h.simple p)
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuousOn (continuous_id (X := ℂ)).continuousOn
  let R := max 1 P
  have hr : 1 ≤ R := le_max_left _ _
  have hp : 0 < R := zero_lt_one.trans_le hr
  refine ⟨max 1 (A*D*R^2), le_max_left _ _, ?_⟩
  intro B _ emb x eq ε he b away
  obtain ⟨z,hk,ez⟩ := cover (emb b)
  have small : ε/R ≤ 1 := (div_le_one hp).mpr
    ((away z ez).trans ((hP z hk).trans (le_max_right _ _)))
  have pos : 0 < ε/R := div_pos he hp
  have sep (p : ℂ) (e : S p = 0) : ε/R ≤ ‖z-p‖ := by
    refine (div_le_self he.le hr).trans (away _ ?_)
    rw [map_sub,ez,hz p e,sub_zero]
  have nz : S z ≠ 0 := by
    intro e
    have := pos.trans_le (sep z e)
    simpa using this
  rw [eq b z (away.ne he) ez nz,show U z / S z ^ 2 = U z / S z * (1 / S z) by
    rw [div_mul_div_comm,mul_one,pow_two],norm_mul]
  calc
    _ ≤ A/(ε/R) * (D/(ε/R)) := mul_le_mul (ba z hk _ pos small sep)
      (bd z hk _ pos small sep) (norm_nonneg _) (div_nonneg hA pos.le)
    _ = A*D*R^2 / ε^2 := by rw [div_div_eq_mul_div,div_div_eq_mul_div]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

#print axioms markedArchCurveX
end Q484.HeightFull
