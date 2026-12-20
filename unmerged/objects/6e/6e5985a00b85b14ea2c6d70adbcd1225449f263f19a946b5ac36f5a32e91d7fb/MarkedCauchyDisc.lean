import Q484.HeightComplex.MarkedArchLaurent

namespace Q484.Height.FW
open scoped Classical
set_option maxHeartbeats 800000

theorem poleTerm_cauchy {P : Periods} {S : Finset ℂ}
    (reg : ∀ z, (∀ k, z ≠ period P k) → AnalyticAt ℂ (wp P) z)
    {C : ℝ} (cp : 1 ≤ C)
    (hb : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ z : ℂ, (∀ k, r ≤ ‖z - period P k‖) → ‖wp P z‖ ≤ C/r^2)
    {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ 1) {z : ℂ} (hz : away P S (4*r) z)
    {u : ℂ} (hu : u ∈ S) (j : ℕ) (hj : 1 ≤ j) :
    ‖poleTerm P u j z‖ ≤ C / (2*r)^(j+1) := by
  have far (w : ℂ) (hw : w ∈ Metric.closedBall z (2*r)) (k : ℤ × ℤ) :
      2*r ≤ ‖w-u-period P k‖ := by
    have h := dist_triangle z w (u + period P k)
    rw [dist_comm z w,dist_eq_norm z,dist_eq_norm w (u + period P k),← sub_sub,← sub_sub] at h
    linarith [hz u hu k,Metric.mem_closedBall.mp hw]
  let f := fun w => wp P (w-u)
  have hd : DifferentiableOn ℂ f (Metric.closedBall z (2*r)) := by
    intro w hw
    have hn : ∀ k, w-u ≠ period P k :=
      fun k => sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (far w hw k)))
    exact ((reg _ hn).differentiableAt.comp w (differentiableAt_id.sub_const u)).differentiableWithinAt
  have hc : DiffContOnCl ℂ f (Metric.ball z (2*r)) :=
    ⟨hd.mono Metric.ball_subset_closedBall,hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hs (w : ℂ) (hw : w ∈ Metric.sphere z (2*r)) : ‖f w‖ ≤ C / (2*r)^2 :=
    hb _ (by positivity) hr' _ (far w (Metric.sphere_subset_closedBall hw))
  cases j with
  | zero => omega
  | succ n =>
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity) hc hs
    have he : ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[n]) f = iteratedDeriv n f := by
      clear h hj
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply',iteratedDeriv_succ,ih]
    simp only [poleTerm,normalized,seed,order,Nat.add_sub_cancel,one_mul,norm_mul,
      norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast]
    change 1 / (((n+1).factorial : ℝ)) * ‖((deriv : (ℂ → ℂ) → ℂ → ℂ)^[n]) f z‖ ≤ _
    rw [he]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    have cp' : 0 < C := by linarith
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,pow_succ]
    field_simp
    <;> nlinarith

end Q484.Height.FW
