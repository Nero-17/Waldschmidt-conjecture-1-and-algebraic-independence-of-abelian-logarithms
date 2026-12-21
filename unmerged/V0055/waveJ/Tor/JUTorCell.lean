import JTTorVolume
import JTTorCellBudget
open MeasureTheory
namespace Q484.Local
theorem fw_cell_sublevel_card {Index X : Type} [PseudoMetricSpace X] [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass] (T : Finset Index) (cell : Index → Set X)
    (hd : Set.PairwiseDisjoint (↑T : Set Index) cell)
    (hs : ∀ i ∈ T, MeasurableSet (cell i))
    (m : ℕ) (hm : 0 < m) (hv : ∀ i ∈ T, (mass (cell i)).toReal = 1 / (m : ℝ))
    (center : Index → X) (f : X → ℝ) {L D r : ℝ} {N : ℕ} (hL : 0 ≤ L)
    (hlip : ∀ x y, f y - f x ≤ L * dist y x)
    (hcenter : ∀ i ∈ T, f (center i) ≤ 1 / (N : ℝ))
    (hdiam : ∀ i ∈ T, ∀ y ∈ cell i, dist y (center i) ≤ D / N)
    (hvol : (mass {y | f y ≤ 1 / (N : ℝ) + L * (D / N)}).toReal ≤ r) :
    (T.card : ℝ) ≤ r * m := by
  apply fwCellVolume_card mass T cell hd hs m hm hv r
  refine le_trans (ENNReal.toReal_mono (measure_ne_top mass _) (measure_mono ?_)) hvol
  intro y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  obtain ⟨hit, hmem⟩ := Set.mem_iUnion.mp hi
  exact fwCellSublevel f hL hlip (hcenter i hit) (hdiam i hit y hmem)
end Q484.Local
