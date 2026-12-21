import JActualMilneImageLimit
import Q484.Spectral.SweepThreshold
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem imageSweepThreshold1657 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w M A L a b : ℝ} (hn : 0 ≤ a+b) (hr : a+b ≤ 2/3) (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    (samples : ∀ t : ℝ, 0 < t → t ≤ 2/3 →
      ∀ l u : ℝ, a < l → b < u → l+u < 1 → ∃ C : ℝ, ∀ δ : ℝ, ∀ hδ : 0 < δ, ∃ (b : ℕ) (rate cost err : ℕ → ℝ),
      Tendsto rate atTop atTop ∧
      Tendsto (fun R : ℕ => err R / (R : ℝ) ^ (r+2)) atTop (𝓝 0) ∧
      (∀ᶠ R : ℕ in atTop, cost R ≤ (R : ℝ) ^ (r+2) * (M + (l+u)*A + L*(patternEntropy t + (l+u-t)*sweepSlope t) + 2*δ*C) + err R) ∧
      ∀ᶠ R : ℕ in atTop, ∃ hr : 0 < R,
        0 ≤ cost R ∧ MeshImageSample (targetImages ordinaryTargets) Subtype.val (P R) (latticeMeshMap (P R) x origin hr hδ)
          (R ^ (r+2)) (b * R ^ (r+3)) (rate R) (cost R))
    : w ≤ M + (a+b)*A + L*patternEntropy (a+b) := by
  apply sweepEntropyLimit w M A L a b hn hr
  intro t ht hu
  let g := fun z : ℝ => M + z*A + L*(patternEntropy t + (z-t)*sweepSlope t)
  have hg : Continuous g := by unfold g; fun_prop
  have hlim : Tendsto (fun z : ℝ => g (a+z+(b+z))) (𝓝[>] 0) (𝓝 (g (a+b))) := by
    have hc : Continuous (fun z : ℝ => g (a+z+(b+z))) := by fun_prop
    simpa only [ContinuousWithinAt, add_zero] using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with z hz hz'
  change 0 < z at hz
  change z < 1/6 at hz'
  obtain ⟨C,hC⟩ := samples t ht hu (a+z) (b+z) (by linarith) (by linarith) (by linarith)
  exact milneImageLimit extension comparison boundary flat P x origin i H hi hm (C := C) hw hC

#print axioms imageSweepThreshold1657
end Q484.Spectral
