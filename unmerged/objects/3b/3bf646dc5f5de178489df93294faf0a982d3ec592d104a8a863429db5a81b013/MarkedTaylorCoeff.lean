import Q484.HeightComplex.MarkedArchLaurent
import Q484.HeightComplex.MarkedChartZeta
namespace Q484.Height.FW
open Filter Topology

theorem markedTaylorDisc (hd : Q484.HeightFull.MarkedArchClassical.classicalZetaDerivative)
    (P : Periods) (u z : ℂ) {r : ℝ} (hr : 0 < r)
    (ha : ∀ k, 4*r ≤ ‖z-u-period P k‖) :
    DifferentiableOn ℂ (fun w => zeta P (z-w)) (Metric.closedBall u (2*r)) ∧
    (∀ᶠ w in 𝓝 u, HasDerivAt (fun w => zeta P (z-w)) (wp P (z-w)) w) := by
  have h (w : ℂ) (hw : w ∈ Metric.closedBall u (2*r)) :
      HasDerivAt (fun w => zeta P (z-w)) (wp P (z-w)) w := by
    have hn : ∀ k, z-w ≠ period P k := by
      intro k he
      have hh := ha k
      rw [← he,show z-u-(z-w) = w-u by ring,← dist_eq_norm] at hh
      linarith [Metric.mem_closedBall.mp hw]
    simpa only [Function.comp_def,neg_mul_neg,mul_one] using
      (hd P _ hn).comp w ((hasDerivAt_id' w).const_sub z)
  exact ⟨fun w hw => (h w hw).differentiableAt.differentiableWithinAt,
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds u (show 0 < 2*r by positivity)) h⟩

private theorem reflectDeriv (f : ℂ → ℂ) (a : ℂ) (n : ℕ) :
    iteratedDeriv n (fun w => f (a-w)) =
      fun w => (-1 : ℂ)^n * ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[n]) f (a-w) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun w => f (a-w)) = fun w => -deriv f (a-w) by
      funext w; rw [deriv_comp_const_sub]]
    funext w
    change iteratedDeriv n (-(fun t => deriv f (a-t))) w = _
    rw [iteratedDeriv_neg n (fun t => deriv f (a-t)),ih (deriv f),Function.iterate_succ_apply]
    simp only [Pi.neg_apply,pow_succ]
    ring

theorem markedTaylorCoeff (P : Periods) (u z : ℂ)
    (h : ∀ᶠ w in 𝓝 u, HasDerivAt (fun w => zeta P (z-w)) (wp P (z-w)) w) (n : ℕ) :
    iteratedDeriv (n+1) (fun w => zeta P (z-w)) u / ((n+1).factorial : ℂ) =
      poleTerm P u (n+1) z := by
  have he : deriv (fun w => zeta P (z-w)) =ᶠ[𝓝 u] fun w => wp P (z-w) :=
    h.mono fun w hw => hw.deriv
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq n]
  have hf : (fun w => wp P (z-w)) = (fun w => (fun t => wp P (t-u)) (z+u-w)) := by
    funext w
    change wp P (z-w) = wp P (z+u-w-u)
    rw [show z+u-w-u = z-w by ring]
  rw [hf, reflectDeriv (fun t => wp P (t-u)) (z+u)]
  simp only [add_sub_cancel_right,poleTerm,normalized,order,seed,Nat.add_sub_cancel,one_mul]
  ring
end Q484.Height.FW




