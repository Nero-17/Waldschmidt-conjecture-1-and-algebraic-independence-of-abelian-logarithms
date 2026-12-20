import Q484.QuantFull.SourceApproxJet

namespace Q484.QuantTheta
open Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main
open Q484.FourierCut Q484.Arch Q484.Smooth
open scoped Classical Matrix
noncomputable section
variable {d m J N : ℕ} {ρ B ε δ : ℝ}
    {A : Type} [Fintype A] [DecidableEq A] [NeZero N]

theorem sourceApproxRow (e : Fin d ≃ Letter A) (M : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : FullGrid A N)
    (f : (Fin d → ℂ) → ℂ) (rows : (Fin d → ℕ) → ℂ)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖symbolDirections M i‖ ≤ ρ*B)
    (hδ : ε * B^J ≤ δ) :
    let x := fun i => (gridPoint (fullGridEquiv A N y ∘ e) i : ℂ)
    (∀ z ∈ Metric.closedBall x ρ, AnalyticAt ℂ f z) →
    (∀ z ∈ Metric.closedBall x ρ, ‖f z - Complex.exp (sourceModeLinear w z)‖ ≤ ε) →
    (∀ k : Fin d → ℕ, (∑ i, k i) < J →
      rows k = holoMultiDeriv (symbolDirections M) k f x / (∏ i, ((k i).factorial : ℂ))) →
    ∀ k : Fin d → ℕ, (∑ i, k i) < J → ‖rows k - mixedMode e M w y k‖ ≤ δ := by
  intro x ha he hj k hk
  rw [hj k hk, ← sourceModeJet]
  exact (sourceApproxJet (symbolDirections M) k f (fun z => Complex.exp (sourceModeLinear w z))
    x hρ hB hv (fun z hz => ⟨ha z hz, ((sourceModeLinear w).analyticAt z).cexp⟩) he hk).trans hδ

theorem sourceApproxBudget {s t : ℝ} (hB : 0 ≤ B)
    (hb : B^J ≤ (2:ℝ)^(s-t)) :
    (1/2 : ℝ)^⌈s⌉₊ * B^J ≤ (2:ℝ)^(-t) := by
  have h : (1/2 : ℝ)^⌈s⌉₊ ≤ (2:ℝ)^(-s) := by
    rw [one_div, inv_pow, Real.rpow_neg (by norm_num)]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil s)
  refine (mul_le_mul h hb (pow_nonneg hB _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), show -s + (s-t) = -t by ring]

end
end Q484.QuantTheta
