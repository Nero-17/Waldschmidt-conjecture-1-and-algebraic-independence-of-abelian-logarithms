import JActualMilneCpMeanFlux
import Q484.Spectral.PlanarGridData
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneChamberFluxLower {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, (R : ℝ) ^ (r+2) * (w - meshFluxCoefficient P directionMeasure * δ)
      ≤ chamberLegFlux P x origin i δ R := by
  have hn : ∀ e, (P 0 e).sites.Nonempty := fun e => ⟨_,H.member e (true,0)⟩
  have lower := meshFluxLower P x origin direction i hn _ directionFlip_preserving
    direction_flip (fun v => directionIntegrable _ (fun b => (direction_continuous b v).continuousOn))
    (fun e => directionFluxIntegrable x _ (hn e)) H.member H.largest hi direction_sub_le w
    (hw.trans (Finset.sum_congr rfl fun e _ =>
      congrArg (fun z => log ((P 0 e).m : ℝ) / log 2 * z)
        (directionFluxIntegral x _ (hn e)).symm)) δ hδ
  filter_upwards [lower] with R hR
  rw [← chamberLegFlux_eq P x origin i δ R (H.sites R) (hm R)]
  exact hR

end Q484.Spectral
