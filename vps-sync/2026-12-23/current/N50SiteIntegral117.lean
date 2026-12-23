import JActualMilneSiteFlux
import JActualMilneChamberFlux

namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation Q484.Unnumbered20
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

theorem n50SiteIntegral117 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    {δ : ℝ} (hδ : 0 < δ)
    (S W : Finset (ℝ × ℝ)) (hs : S.Nonempty) (hW : ∀ v ∈ W, v ≠ 0)
    (h : ℕ → ℕ) (rate M : ℕ → ℝ) (C : ℝ)
    (hr : Tendsto rate atTop atTop)
    (den : Tendsto (fun R : ℕ => (log (2 + (h R : ℝ)) / log 2) / (R : ℝ)^(r+2)) atTop (𝓝 0))
    (ev : ∀ᶠ R : ℕ in atTop, milneSiteSample S W (R^(r+2)) (h R) (rate R) (M R) C
      (chamberLegFlux P x origin i δ R)) :
    ∃ loss : ℕ → ℝ, Tendsto (fun R : ℕ => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0) ∧
      ∀ᶠ R : ℕ in atTop, (R : ℝ)^(r+2) * w ≤ M R + loss R +
        (R : ℝ)^(r+2) * (meshFluxCoefficient P directionMeasure * δ) := by
  have mono : StrictMono (fun R : ℕ => R^(r+2)) := by
    intro a b hab
    exact Nat.pow_lt_pow_left hab (by omega)
  obtain ⟨loss,small,bound⟩ := milneSiteFlux extension comparison boundary S W hs hW
    (fun R => R^(r+2)) h rate M (chamberLegFlux P x origin i δ) C mono hr
    (by simpa only [Nat.cast_pow] using den) ev
  refine ⟨loss, by simpa only [Nat.cast_pow] using small, ?_⟩
  filter_upwards [milneChamberFluxLower P x origin i H hi hm hw hδ, bound] with R lo up
  have hle := lo.trans up
  rw [mul_sub] at hle
  exact sub_le_iff_le_add.mp hle

#print axioms n50SiteIntegral117
end Q484.Spectral
