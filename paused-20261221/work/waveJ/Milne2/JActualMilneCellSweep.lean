import JActualMilneGridSweep
import JActualAppMeshSample
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneCellSweep (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (flat : atgComplexFlat25)
    {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) (H : MeshChamberData P x direction i)
    (hi : ∀ e, Measurable (i e)) (hm : ∀ R a, (P R a).m = (P 0 a).m)
    {w : ℝ} (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      Q484.Tensor.δ (↑((P 0 e).sites.image x) : Set (ℝ × ℝ)))
    {δ : ℝ} (hδ : 0 < δ) (b q : ℕ) (ε l u M W A L : ℝ)
    (hq : 0 < q) (he : 0 ≤ ε) (hl : log (1+3*ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u)
    (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) (hM : 0 ≤ M+3*W) (hA : 0 ≤ A-M) (hL : 0 ≤ L)
    (cells : ∀ R : ℕ, 0 < R → ∃ (g : Fin r → ℝ) (c : PortChoice (P R) g)
      (E Z G : CellArray c ℝ),
      (∀ s t, latticeCellMatrix c s t = ((E s t + (Z s t + G s t) : ℝ) : ℂ)) ∧
      Real.sqrt (frobeniusSq (fun s t => (E s t : ℂ))) /
        Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε ∧
      (∀ s t, ∃ a : ℤ, Z s t = (a : ℝ) / 2 ^ b) ∧
      (∀ s t, ∃ a : ℤ, G s t = 2 ^ q * (a : ℝ)) ∧
      ∀ (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ),
        (∀ o, terminalImage (targetImages ordinaryTargets) x (Q o) (t o)) →
        ∀ p : GridProfile r R l u,
          (∑ o, sweepCellValue p Q (latticeSiteAlphabet (P R)) (latticeCellFamily c E Z G) t o / R) ≤
            gridAllowance r R (M+3*W) (A-M) L l u 0 0 p) :
    Nonempty (SweepEstimates w (M+3*W) (A-M) L l u
      (max (2 * meshLoad P 0) (meshFluxCoefficient P directionMeasure)) δ) := by
  refine milneGridSweep extension comparison boundary flat P x origin i H hi hm hw hδ
    b q ε l u (M+3*W) (A-M) L hq he hl hu hl0 hu0 hM hA hL ?_
  dsimp only
  intro T _ scale R hR hpos
  obtain ⟨g,c,E,Z,G,split,hε,hZ,hG,budget⟩ := cells R hR
  exact actualMeshSample29 c E Z G split b q ε l u hε hq hu hl hZ hG
    x origin hR hδ M W A L T hl0 hu0 H.injective scale budget hpos

end Q484.Spectral

