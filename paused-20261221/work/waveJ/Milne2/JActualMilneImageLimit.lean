import JActualMilneTerminalSample
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneImageLimit (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w M C : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    (samples : ∀ δ : ℝ, ∀ hδ : 0 < δ, ∃ (b : ℕ) (rate cost err : ℕ → ℝ),
      Tendsto rate atTop atTop ∧
      Tendsto (fun R : ℕ => err R / (R : ℝ) ^ (r+2)) atTop (𝓝 0) ∧
      (∀ᶠ R : ℕ in atTop, cost R ≤ (R : ℝ) ^ (r+2) * (M + 2*δ*C) + err R) ∧
      ∀ᶠ R : ℕ in atTop, ∃ hr : 0 < R,
        0 ≤ cost R ∧ MeshImageSample (targetImages ordinaryTargets) Subtype.val (P R) (latticeMeshMap (P R) x origin hr hδ)
          (R ^ (r+2)) (b * R ^ (r+3)) (rate R) (cost R)) : w ≤ M := by
  refine milneTerminalLimit extension comparison boundary flat P x origin i H hi hm (C := C) hw ?_
  intro δ hδ
  obtain ⟨b,rate,cost,err,hr,herr,hcost,ev⟩ := samples δ hδ
  refine ⟨b,rate,cost,err,(∑ a, ((P 0 a).sites.card : ℝ) * r * (P 0 a).m),hr,herr,hcost,?_⟩
  filter_upwards [ev,hr.eventually (eventually_ge_atTop 2)] with R hs hrate
  obtain ⟨hR,hc,hsamp⟩ := hs
  refine ⟨hR,?_⟩
  have h1 : (1:ℝ) ≤ ((R^(r+2):ℕ):ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (r+2) hR.ne')
  have ht := milneImageToTerminal H Subtype.val (latticeMeshMap (P R) x origin hR hδ)
    hc (hrate.trans (le_mul_of_one_le_right (by linarith only [hrate]) h1)) hsamp
  simpa only [H.sites R,hm R] using ht

end Q484.Spectral
