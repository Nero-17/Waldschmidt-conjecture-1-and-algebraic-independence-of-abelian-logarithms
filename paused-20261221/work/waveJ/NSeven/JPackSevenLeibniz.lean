import JPackSevenConvolution
namespace Q484.PackSeven

theorem actual_deriv_leibniz (q : ℕ) (f g : ℝ → ℂ) (x : ℝ)
    (A B : ℝ) (hf : ContDiff ℝ q f) (hg : ContDiff ℝ q g)
    (hfj : ∀ k ≤ q, ‖iteratedDeriv k f x‖ ≤ A * B ^ k)
    (hgj : ∀ k ≤ q, ‖iteratedDeriv k g x‖ ≤ B ^ k) :
    ‖iteratedDeriv q (f * g) x‖ ≤ A * (B + B) ^ q := by
  have hex : iteratedDeriv q (f * g) x =
      ∑ k ∈ Finset.range (q + 1), (q.choose k : ℂ) * iteratedDeriv k f x *
        iteratedDeriv (q - k) g x := by
    have hf' : ContDiffAt ℝ q f x := hf.contDiffAt
    have hg' : ContDiffAt ℝ q g x := hg.contDiffAt
    simpa [nsmul_eq_mul, Algebra.smul_def, mul_assoc] using (iteratedDeriv_mul hf' hg')
  rw [hex]
  exact leibniz_bound q (fun k => iteratedDeriv k f x) (fun k => iteratedDeriv k g x)
    A B hfj hgj

end Q484.PackSeven
