import JVTorHaar
import JVTorNorm

open MeasureTheory
open scoped NNReal
namespace Q484.Local

theorem fw_translated_cell_mass {I X : Type} [AddCommGroup X]
    [MeasurableSpace X] [MeasurableAdd X] (mass : Measure X)
    [Measure.IsAddLeftInvariant mass] [IsProbabilityMeasure mass]
    (G : Finset I) (center : I → X) (box : Set X) (hb : MeasurableSet box)
    (hd : Set.PairwiseDisjoint (↑G : Set I) (fun i => {x | x - center i ∈ box}))
    (hu : (⋃ i ∈ G, {x | x - center i ∈ box}) = Set.univ) :
    ∀ i ∈ G, (mass {x | x - center i ∈ box}).toReal = 1 / (G.card : ℝ) := by
  have hs : ∀ i ∈ G, MeasurableSet {x | x - center i ∈ box} := by
    intro i _
    simp only [sub_eq_add_neg]
    exact hb.preimage (measurable_id.add_const _)
  refine fwCellVolume_of_translations mass G (fun i => {x | x - center i ∈ box})
    (fwCellMass_sum_one mass G _ hd hs hu) ?_
  intro i hi j _
  refine ⟨fun x => center i - center j + x,
    measurePreserving_add_left mass (center i - center j), hs i hi, ?_⟩
  ext x
  change center i - center j + x - center i ∈ box ↔ x - center j ∈ box
  rw [show center i - center j + x - center i = x - center j by abel]

theorem fw_translated_grid_count {I X E : Type} [AddCommGroup X]
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableAdd X]
    [SeminormedAddCommGroup E] (mass : Measure X)
    [Measure.IsAddLeftInvariant mass] [IsProbabilityMeasure mass]
    (G T : Finset I) (hg : G.Nonempty) (ht : T ⊆ G)
    (center : I → X) (box : Set X) (hb : MeasurableSet box)
    (hd : Set.PairwiseDisjoint (↑G : Set I) (fun i => {x | x - center i ∈ box}))
    (hu : (⋃ i ∈ G, {x | x - center i ∈ box}) = Set.univ)
    (s : X → E) {K : ℝ≥0} (hl : LipschitzWith K s)
    {D C ε : ℝ} {N : ℕ} (hn : 0 < N) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hcenter : ∀ i ∈ T, ‖s (center i)‖ ≤ 1 / (N : ℝ))
    (hdiam : ∀ i ∈ T, ∀ y : X, y - center i ∈ box → dist y (center i) ≤ D / N)
    (hvol : ∀ t : ℝ, 0 < t → (mass {y | ‖s y‖ ≤ t}).toReal ≤ C * t ^ ε) :
    (T.card : ℝ) ≤ C * (1 + (K : ℝ) * D) ^ ε * (N : ℝ) ^ (-ε) * G.card := by
  refine fw_norm_grid_card mass T (fun i => {x | x - center i ∈ box})
    (fun _ hi _ hj hne => hd (ht hi) (ht hj) hne) ?_ G.card
    (Finset.card_pos.mpr hg) (fun i hi =>
      fw_translated_cell_mass mass G center box hb hd hu i (ht hi))
    center s hl hn hc hD hcenter hdiam hvol
  intro i _
  simp only [sub_eq_add_neg]
  exact hb.preimage (measurable_id.add_const _)

end Q484.Local
