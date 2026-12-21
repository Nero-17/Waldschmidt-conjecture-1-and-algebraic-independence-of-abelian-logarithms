import JZTorDensity
import JVTorHaar

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

theorem fw_haar_chart_mass {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (mass : Measure X) (base : Measure Y) (U : Set X) (chart : X → Y)
    (hchart : Measurable chart) (density : Y → ℝ≥0∞)
    (hpush : (mass.restrict U).map chart = base.withDensity density)
    (S : Set Y) (hs : MeasurableSet S) (C : ℝ≥0∞)
    (hd : ∀ y ∈ S, density y ≤ C) :
    mass (chart ⁻¹' S ∩ U) ≤ C * base S := by
  have h := fw_density_local_mass base density S hs C hd
  rw [← hpush, Measure.map_apply hchart hs, Measure.restrict_apply (hchart hs)] at h
  exact h

theorem fw_haar_chart_grid {X Y I : Type} [AddGroup X]
    [MeasurableSpace X] [MeasurableAdd X] [MeasurableSpace Y]
    (mass : Measure X) [Measure.IsAddLeftInvariant mass] [IsProbabilityMeasure mass]
    (base : Measure Y) (U : Set X) (chart : X → Y)
    (hchart : Measurable chart) (density : Y → ℝ≥0∞)
    (hpush : (mass.restrict U).map chart = base.withDensity density)
    (S : Set Y) (hs : MeasurableSet S) (hfin : base S ≠ ⊤)
    (C : ℝ≥0∞) (hc : C ≠ ⊤) (hd : ∀ y ∈ S, density y ≤ C)
    (G T : Finset I) (hn : G.Nonempty) (ht : T ⊆ G) (cell : I → Set X)
    (hdis : Set.PairwiseDisjoint (↑G : Set I) cell)
    (hmeas : ∀ i ∈ G, MeasurableSet (cell i))
    (hu : (⋃ i ∈ G, cell i) = Set.univ)
    (htrans : ∀ i ∈ G, ∀ j ∈ G, ∃ a : X, (fun x => a + x) ⁻¹' cell i = cell j)
    (hsub : (⋃ i ∈ T, cell i) ⊆ chart ⁻¹' S ∩ U) :
    (T.card : ℝ) ≤ C.toReal * (base S).toReal * G.card := by
  have hv : ∀ i ∈ G, (mass (cell i)).toReal = 1 / (G.card : ℝ) := by
    refine fwCellVolume_of_translations mass G cell
      (fwCellMass_sum_one mass G cell hdis hmeas hu) ?_
    intro i hi j hj
    obtain ⟨a, ha⟩ := htrans i hi j hj
    exact ⟨fun x => a + x, measurePreserving_add_left mass a, hmeas i hi, ha⟩
  have hdisT : Set.PairwiseDisjoint (↑T : Set I) cell := by
    intro i hi j hj hij
    exact hdis (ht hi) (ht hj) hij
  apply fwCellVolume_card mass T cell hdisT
    (fun i hi => hmeas i (ht hi)) G.card (Finset.card_pos.mpr hn)
    (fun i hi => hv i (ht hi)) (C.toReal * (base S).toReal)
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hc hfin)
    ((measure_mono hsub).trans
      (fw_haar_chart_mass mass base U chart hchart density hpush S hs C hd))

end Q484.Local
