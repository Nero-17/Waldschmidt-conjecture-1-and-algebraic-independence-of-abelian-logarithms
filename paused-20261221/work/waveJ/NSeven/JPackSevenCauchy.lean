import JPackSevenConvolution
open Metric
namespace Q484.PackSeven

theorem analytic_leibniz (f : ℂ → ℂ) (z : ℂ) (A R : ℝ) (q : ℕ)
    (hA : 0 ≤ A) (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball z R))
    (hs : ∀ w ∈ sphere z R, ‖f w‖ ≤ A)
    (g : ℕ → ℂ) (hg : ∀ k ≤ q, ‖g k‖ ≤ ((q : ℝ)/R)^k) :
    ‖∑ k ∈ Finset.range (q+1), (q.choose k : ℂ) * iteratedDeriv k f z * g (q-k)‖ ≤
      A * ((q : ℝ)/R + (q : ℝ)/R)^q := by
  refine leibniz_bound q (fun k => iteratedDeriv k f z) g A ((q : ℝ)/R) ?_ hg
  intro k hk
  have hfac : ∀ j ≤ q, j.factorial ≤ q^j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Nat.factorial_succ, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hj)) hj
  have hfac' : (k.factorial : ℝ) ≤ (q : ℝ)^k := by exact_mod_cast hfac k hk
  have hc : ‖iteratedDeriv k f z‖ ≤ (k.factorial : ℝ) * A / R^k := by
    apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    all_goals assumption
  calc
    _ ≤ (k.factorial : ℝ) * A / R^k := hc
    _ ≤ (q : ℝ)^k * A / R^k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac' hA) (pow_nonneg hR.le k)
    _ = _ := by rw [div_pow]; ring

end Q484.PackSeven
