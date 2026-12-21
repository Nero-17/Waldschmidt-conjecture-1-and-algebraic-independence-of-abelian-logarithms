import JActualMilneCompleteGridSweep
import JActualAppCompleteMeshZero
import Q484.Spectral.SweepAssembly
namespace Q484.Spectral
open Q484.Unnumbered20 Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneCompleteThreshold (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    (b q : ℕ) (ε M A L : ℝ) (hq : 0 < q) (he : 0 ≤ ε)
    (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (hrho : log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ)) ≤ 2/3)
    (cells : ∀ R : ℕ, 0 < R → ∃ (g : Fin r → ℝ) (c : PortChoice (P R) g)
      (E Z G : CellArray c ℝ),
      (∀ s t, latticeCellMatrix c s t = ((E s t + (Z s t + G s t) : ℝ) : ℂ)) ∧
      Real.sqrt (frobeniusSq (fun s t => (E s t : ℂ))) /
        Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε ∧
      (∀ s t, ∃ a : ℤ, Z s t = (a : ℝ) / 2 ^ b) ∧
      (∀ s t, ∃ a : ℤ, G s t = 2 ^ q * (a : ℝ)) ∧

      siteDiameter x * (log (Fintype.card (∀ i, latticeSiteAlphabet (P R) i)) / log 2) ≤ A ∧
      ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
        f.cost (Fin r) x (fun j => j ∈ (Set.univ : Set (Fin r)) → ZMod 2)
          (fullDiagonal Set.univ (ZMod 2)) ≤ L ∧
        (latticeCellArray c Z ≠ 0 →
          f.cost (Fin r) x (latticeSiteAlphabet (P R)) (latticeCellArray c Z) ≤ M)) :
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    w ≤ M + ρ * A + L * patternEntropy ρ := by
  have hl0 : 0 ≤ log (1+3*ε) / log 2 :=
    div_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num))
  have hu0 : 0 ≤ (b : ℝ) / (b + (q : ℝ)) := by positivity
  have hn := add_nonneg hl0 hu0
  refine le_trans (planarOfSweep w M (max A M - M) L _ _ hL hn hrho ?_) ?_
  · intro l u hl hu _
    refine ⟨max (2 * meshLoad P 0) (meshFluxCoefficient P directionMeasure), ?_⟩
    intro δ hδ
    refine milneCompleteGridSweep extension comparison boundary P x origin i H hi hm hw hδ
      b q ε l u M (max A M - M) L hq he hl hu (hl0.trans hl.le) (hu0.trans hu.le)
      hM (sub_nonneg.mpr (le_max_right A M)) hL ?_
    dsimp only
    intro T _ scale R hR hpos
    obtain ⟨g,c,E,Z,G,split,hε,hZ,hG,budget,main⟩ := cells R hR
    exact actualCompleteMeshZero29 c E Z G split b q ε l u hε hq hu hl hZ hG x origin hR hδ
      M (max A M) L T (hl0.trans hl.le) (hu0.trans hu.le) H.injective scale (le_max_right A M) hL hM (budget.trans (le_max_left A M)) main hpos
  · have bound : max A M - M ≤ A := sub_le_iff_le_add.mpr
      (max_le (le_add_of_nonneg_right hM) (le_add_of_nonneg_left ha))
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left bound hn)) le_rfl

#print axioms milneCompleteThreshold
end Q484.Spectral
