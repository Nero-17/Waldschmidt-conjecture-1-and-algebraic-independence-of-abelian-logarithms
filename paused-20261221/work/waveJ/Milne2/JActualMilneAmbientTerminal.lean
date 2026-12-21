import JActualMilneTerminalLimit
import JActualMilneAmbientPlane
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneAmbientTerminalLimit (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (T : ImageTarget) (ordinary : T.ordinary)
    (f : ℝ × ℝ → T.Y) (iso : ∀ a b, T.dist (f a) (f b) = cartesianLength a b)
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
  exact milneTerminalLimit extension comparison boundary
    (Q484.Main.actualMilneAmbientPlane T ordinary f iso).1 P x origin i H hi hm
    (C := C) hw samples

end Q484.Spectral
