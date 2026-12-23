import JActualHeightMarkedLeading
import Mathlib.Analysis.Calculus.Deriv.Basic
open Filter Topology
namespace Q484.Height

theorem actualMarkedDerivative {K : Type*} [NontriviallyNormedField K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (q σ d : K → K)
    (hq0 : q 0 = 0) (hσ0 : σ 0 = 0)
    (hq : HasDerivAt q 1 0) (hσ : HasDerivAt σ 1 0)
    (hd : ∀ᶠ t in 𝓝[≠] (0 : K), ∃ u : K, ‖u‖ = 1 ∧ d t = t * u) :
    ∀ᶠ t in 𝓝[≠] (0 : K),
      ‖q t - t‖ < ‖t‖ ∧ ‖σ (q t) - q t‖ < ‖q t‖ ∧
      ‖σ (q t)‖ = ‖d t‖ ∧ ‖q t‖ = ‖t‖ ∧ d t ≠ 0 ∧ σ (q t) ≠ 0 := by
  have bound (f : K → K) (hf0 : f 0 = 0) (hf : HasDerivAt f 1 0) :
      ∀ᶠ x in 𝓝 (0 : K), ‖f x - x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp hf
    simpa [hf0, smul_eq_mul] using ho.def (show (0 : ℝ) < 1 / 2 by norm_num)
  have strict (x : K) (hx : x ≠ 0) : (1 / 2 : ℝ) * ‖x‖ < ‖x‖ :=
    mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) (by norm_num : (1 / 2 : ℝ) < 1)
  have hqt : Tendsto q (𝓝[≠] (0 : K)) (𝓝 (0 : K)) := by
    have hc : Tendsto q (𝓝 (0 : K)) (𝓝 (0 : K)) := by
      simpa [hq0] using hq.continuousAt.tendsto
    exact hc.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, (bound q hq0 hq).filter_mono nhdsWithin_le_nhds,
    hqt.eventually (bound σ hσ0 hσ), hd] with t ht h1 h2 h3
  have eq := lt_of_le_of_lt h1 (strict t ht)
  have hn : q t ≠ 0 := by
    intro e
    simpa [e] using eq
  have es := lt_of_le_of_lt h2 (strict (q t) hn)
  exact ⟨eq, es, actualMarkedLeading ultra t (q t) (d t) (σ (q t)) ht eq es h3⟩
end Q484.Height
