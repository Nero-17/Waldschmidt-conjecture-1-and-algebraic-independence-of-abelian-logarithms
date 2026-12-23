import Mathlib

namespace Q484.PackSeven
open scoped InnerProductSpace

/- N6Kodaira, TeX 854–859. For the shifted operator of N6WeakHarmonicJet
apply n6OrbitMomentBound on each orbit in the generating family before
passing to the dense span and weak-kernel sampling. The actual symmetric
action P, the generators v from first and sections, and their exponential
moment estimates with common R and individual C remain to be supplied. -/
theorem n6OrbitMomentBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (symm : P.IsSymmetric) (v : E)
    (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (growth : ∀ n : ℕ, ‖(P ^ n) v‖ ≤ C * R ^ n) :
    ‖P v‖ ≤ R * ‖v‖ := by
  by_cases hz : v = 0
  · simp [hz]
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hz
  rcases hR.eq_or_lt with he | hr
  · simpa only [← he,pow_one,mul_zero,zero_mul] using growth 1
  let x : ℕ → E := fun n => (P ^ n) v
  have x0 : x 0 = v := by
    unfold x
    rw [pow_zero] <;> rfl
  have step (n : ℕ) : x (n+1) = P (x n) := by
    unfold x
    rw [pow_succ'] <;> rfl
  have convex (n : ℕ) : ‖x (n+1)‖ ^ 2 ≤ ‖x n‖ * ‖x (n+2)‖ := by
    rw [← real_inner_self_eq_norm_sq,step (n+1),step n,symm (x n) (P (x n))]
    exact real_inner_le_norm _ _
  by_contra! bad
  let q := ‖P v‖ / ‖v‖
  have hq : R < q := (lt_div_iff₀ hv).mpr bad
  have pos : 0 < q := hr.trans hq
  have ratio (n : ℕ) : 0 < ‖x n‖ ∧ q * ‖x n‖ ≤ ‖x (n+1)‖ := by
    induction n with
    | zero =>
      rw [step,x0]
      exact ⟨hv,(div_mul_cancel₀ _ hv.ne').le⟩
    | succ n ih =>
      have hn := (mul_pos pos ih.1).trans_le ih.2
      refine ⟨hn, (mul_le_mul_iff_right₀ ih.1).mp ?_⟩
      calc
        ‖x n‖ * (q * ‖x (n+1)‖) = q * ‖x n‖ * ‖x (n+1)‖ := by ring
        _ ≤ ‖x (n+1)‖ ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right ih.2 hn.le
        _ ≤ _ := convex n
  have lower (n : ℕ) : q ^ n * ‖v‖ ≤ ‖x n‖ := by
    induction n with
    | zero => simp [x0]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih pos.le).trans (ratio n).2
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / ‖v‖) ((one_lt_div hr).mpr hq)
  rw [div_pow,div_lt_div_iff₀ hv (pow_pos hr n)] at hn
  exact (not_lt_of_ge ((lower n).trans (growth n))) hn

#print axioms n6OrbitMomentBound
end Q484.PackSeven
