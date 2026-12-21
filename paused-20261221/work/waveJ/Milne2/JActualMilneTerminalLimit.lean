import JActualMilneChamberFlux
import JActualMilneFixedNetwork
import Q484.Spectral.LatticeHeightRate
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneTerminalLimit (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w M C : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    (samples : ∀ δ : ℝ, ∀ hδ : 0 < δ, ∃ (b : ℕ) (rate cost err : ℕ → ℝ) (B : ℝ),
      Tendsto rate atTop atTop ∧
      Tendsto (fun R : ℕ => err R / (R : ℝ) ^ (r+2)) atTop (𝓝 0) ∧
      (∀ᶠ R : ℕ in atTop, cost R ≤ (R : ℝ) ^ (r+2) * (M + 2*δ*C) + err R) ∧
      ∀ᶠ R : ℕ in atTop, ∃ hr : 0 < R,
        terminalSample ordinaryTargets H Subtype.val R (latticeMeshMap (P R) x origin hr hδ)
          (R ^ (r+2)) (b * R ^ (r+3)) (rate R) (cost R) B) : w ≤ M := by
  let F := meshFluxCoefficient P directionMeasure
  have fixed : ∀ δ : ℝ, 0 < δ → w ≤ M + δ * (F + 2*C) := by
    intro δ hδ
    obtain ⟨b,rate,cost,err,B,hr,herr,hcost,ev⟩ := samples δ hδ
    obtain ⟨loss,hsmall,hflux⟩ :=
      (inputsFromATG25 extension comparison boundary flat).1 P x origin i hδ H hi
        (directionWalls_ne_zero x H.injective) H.sameStar
        (fun R => R ^ (r+2)) (fun R => b * R ^ (r+3)) rate cost B
        ⟨latticeScale_strictMono r,latticeScale_atTop r,hr,
        by simpa only [one_mul] using milneFixedDenominator r b 1,ev⟩
    have hloss : Tendsto (fun R : ℕ => loss R / (R : ℝ) ^ (r+2)) atTop (𝓝 0) := by
      simpa only [Nat.cast_pow] using hsmall
    have lower := milneChamberFluxLower P x origin i H hi hm hw hδ
    have hlim : Tendsto (fun R : ℕ => (err R + loss R) / (R : ℝ) ^ (r+2))
        atTop (𝓝 0) := by simpa only [add_div,zero_add] using herr.add hloss
    have hev : ∀ᶠ R : ℕ in atTop, w ≤ M + δ * (F + 2*C) +
        (err R + loss R) / (R : ℝ) ^ (r+2) := by
      filter_upwards [lower,hcost,hflux,eventually_gt_atTop (0 : ℕ)] with R hl hc hf hR
      have hp : 0 < (R : ℝ) ^ (r+2) := by positivity
      rw [add_comm (M + δ * (F + 2*C)),← sub_le_iff_le_add,le_div_iff₀ hp]
      dsimp only [F]
      linarith only [hl,hc,hf]
    have ht : Tendsto (fun R : ℕ => M + δ * (F + 2*C) +
        (err R + loss R) / (R : ℝ) ^ (r+2)) atTop (𝓝 (M + δ * (F + 2*C) + 0)) :=
      tendsto_const_nhds.add hlim
    simpa only [add_zero] using ge_of_tendsto ht hev
  have ht : Tendsto (fun δ : ℝ => M + δ * (F + 2*C))
      (𝓝[>] (0 : ℝ)) (𝓝 (M + 0 * (F + 2*C))) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), w ≤ M + δ * (F + 2*C) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact fixed δ hδ
  simpa using ge_of_tendsto ht hev

end Q484.Spectral
