import JActualAppChainExcess
import Q484.Spectral.PatternEntropyThree

namespace Q484.Spectral
open Real Filter Topology

set_option maxRecDepth 8192 in
theorem actualChainLimit29 (ρ U A w γ t err : ℕ → ℝ) (C : ℝ)
    (hr : Tendsto (fun i => ρ i * U i ^ 101) atTop (𝓝 0))
    (hgap : Tendsto (fun i => t i * γ i / 2 - err i) atTop atTop)
    (hdata : ∀ᶠ i in atTop, ρ i ∈ Set.Icc (0 : ℝ) (2/3) ∧
      γ i ∈ Set.Icc (0 : ℝ) (1/2) ∧ A i - w i ≤ C * U i ^ 101 ∧
      (1-ρ i)*(w i-(w i-t i*γ i/2+err i)) ≤
        ρ i*(A i-w i)+(1+2*γ i)*patternEntropy (ρ i)) : False := by
  have hs : Tendsto (fun i => C * (ρ i * U i ^ 101)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul C
  obtain ⟨i,⟨hrho,hgamma,hA,hm⟩,hsmall,hbig⟩ :=
    (hdata.and ((hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
      (hgap.eventually (eventually_gt_atTop 15)))).exists
  apply actualChainGap29 (ρ i) (A i) (w i) (γ i) (t i) (err i) hrho.2 _ _ hbig hm
  · exact (mul_le_mul_of_nonneg_left hA hrho.1).trans
      ((show ρ i * (C * U i ^ 101) = C * (ρ i * U i ^ 101) by ring).trans_le hsmall.le)
  · have hlog : log 3 / log 2 ≤ 2 := by
      apply (div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr
      have h := log_le_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2*2)
      rw [Real.log_mul (by norm_num) (by norm_num)] at h
      linarith
    have he := (patternEntropy_le_log_three (ρ i) ⟨hrho.1,by linarith [hrho.2]⟩).trans hlog
    exact (mul_le_mul_of_nonneg_left he (by linarith [hgamma.1] : 0 ≤ 1 + 2 * γ i)).trans
      (by linarith [hgamma.2])

#print axioms actualChainLimit29
end Q484.Spectral
