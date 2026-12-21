import JActualMilneNetwork
import Q484.Spectral.SweepRates
namespace Q484.Spectral
open Real Filter Topology

theorem milneFixedDenominator (r b : ℕ) (Δ : ℝ) :
    Tendsto (fun R : ℕ =>
      Δ * (log (2 + ((b * R ^ (r+3) : ℕ) : ℝ)) / log 2) /
        ((R ^ (r+2) : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa only [Nat.cast_mul,Nat.cast_pow,mul_div_assoc,mul_zero] using
    (tendsto_const_nhds (x := Δ)).mul (sweep_denominator_log₂ r b)

def milneFixedNetworkFlux : Prop :=
  ∀ (S W : Finset (ℝ × ℝ)), S.Nonempty → (∀ v ∈ W, v ≠ 0) →
    ∀ (r b : ℕ) (rate M flux : ℕ → ℝ) (C : ℝ),
    Tendsto rate atTop atTop →
    (∀ᶠ R in atTop, milneNetworkSample S W (R ^ (r+2)) (b * R ^ (r+3))
      (rate R) (M R) C (flux R)) →
    ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / ((R ^ (r+2) : ℕ) : ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ R in atTop, flux R ≤ M R + loss R

theorem milneFixedNetworkOfATG (ref : ATG58Boundary71Plane25) : milneFixedNetworkFlux := by
  intro S W hs hw r b rate M flux C hr ev
  have mono : StrictMono (fun R : ℕ => R ^ (r+2)) := by
    intro a c hac
    exact Nat.pow_lt_pow_left hac (by omega)
  refine ref S W hs hw (fun R => R ^ (r+2)) (fun R => b * R ^ (r+3))
    rate M flux C mono mono.tendsto_atTop hr ?_ ?_
  · simpa only [one_mul] using milneFixedDenominator r b 1
  · filter_upwards [ev,hr.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (0 : ℕ)] with R h hrate hR
    exact milneSampleFromNetwork (by positivity) h

end Q484.Spectral
