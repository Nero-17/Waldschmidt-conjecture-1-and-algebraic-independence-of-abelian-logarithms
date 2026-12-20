import Q484.JointCrystal.PairDiscGroupN7
import Q484.Readout.StationSeries

namespace Q484.Arch
open Filter Topology Q484.Readout Q484.Smooth

theorem pairDiscErrorN7 {d : ℕ} (a : (Fin d → ℕ) → ℂ)
    (F : (Fin d → ℂ) → ℂ) (phase : ℂ) (w : Fin d → ℂ)
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hs : ∀ᶠ ξ in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => a α * ∏ j, ξ j ^ α j) (F ξ)) :
    let E := fun ξ : Fin d → ℂ => F ξ - phase * Complex.exp (∑ j, w j * ξ j)
    (∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun t : ℂ => E (t • v)) (Metric.ball 0 R)) →
    (∀ ξ, ‖ξ‖ ≤ r → ‖E ξ‖ ≤ B) → ∀ k : Fin d → ℕ,
      ‖a k - phase * (∏ j, w j ^ k j / ((k j).factorial : ℂ))‖ ≤ B / r^(∑ i, k i) := by
  intro E hd hb k
  refine pairDiscEstimateN7
    (fun α => a α - stationJetCoeff (fun _ : Unit => phase) (fun _ => w) () α)
    E hr hrR ?_ hd hb k
  intro v _
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℂ => t • v) := by fun_prop
    simpa only [zero_smul] using hc.tendsto 0
  filter_upwards [ht.eventually hs] with t h
  have he := stationSeries (fun _ : Unit => phase) (fun _ => w) () 1 (t • v)
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at he
  refine (h.sub he).congr_fun ?_
  intro α
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, sub_mul, mul_assoc]

#print axioms pairDiscErrorN7
end Q484.Arch
