import JTTorVolume
import Mathlib.MeasureTheory.Group.Measure

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

theorem fwCellMass_sum_one {X Index : Type*} [MeasurableSpace X]
    (mass : Measure X) [IsProbabilityMeasure mass] (G : Finset Index) (cell : Index → Set X)
    (hd : Set.PairwiseDisjoint (↑G : Set Index) cell)
    (hs : ∀ i ∈ G, MeasurableSet (cell i))
    (hu : (⋃ i ∈ G, cell i) = Set.univ) :
    ∑ j ∈ G, (mass (cell j)).toReal = 1 := by
  have h := measure_biUnion_finset (μ := mass) hd hs
  rw [hu, measure_univ] at h
  rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top mass (cell i)), ← h,
    ENNReal.toReal_one]

theorem fwCellVolume_of_translations {X Index : Type*} [MeasurableSpace X]
    (mass : Measure X) (G : Finset Index) (cell : Index → Set X)
    (hn : ∑ j ∈ G, (mass (cell j)).toReal = 1)
    (ht : ∀ i ∈ G, ∀ j ∈ G, ∃ f : X → X,
      MeasurePreserving f mass mass ∧ MeasurableSet (cell i) ∧ f ⁻¹' cell i = cell j) :
    ∀ i ∈ G, (mass (cell i)).toReal = 1 / (G.card : ℝ) := by
  intro i hi
  have hc : (G.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩).ne'
  apply (eq_div_iff hc).2
  calc
    (mass (cell i)).toReal * (G.card : ℝ) = ∑ _j ∈ G, (mass (cell i)).toReal := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ j ∈ G, (mass (cell j)).toReal := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      obtain ⟨f, hf, hs, he⟩ := ht i hi j hj
      rw [← he, hf.measure_preimage hs.nullMeasurableSet]
    _ = 1 := hn

theorem fwCellVolume_mul_left {X Index : Type*} [Group X]
    [MeasurableSpace X] [MeasurableMul X]
    (mass : Measure X) [Measure.IsMulLeftInvariant mass]
    [IsProbabilityMeasure mass] (G : Finset Index) (cell : Index → Set X)
    (hd : Set.PairwiseDisjoint (↑G : Set Index) cell)
    (hs : ∀ i ∈ G, MeasurableSet (cell i))
    (hu : (⋃ i ∈ G, cell i) = Set.univ)
    (ht : ∀ i ∈ G, ∀ j ∈ G, ∃ a : X,
      (fun x => a * x) ⁻¹' cell i = cell j) :
    ∀ i ∈ G, (mass (cell i)).toReal = 1 / (G.card : ℝ) := by
  refine fwCellVolume_of_translations mass G cell
    (fwCellMass_sum_one mass G cell hd hs hu) ?_
  intro i hi j hj
  obtain ⟨a, ha⟩ := ht i hi j hj
  exact ⟨fun x => a * x, measurePreserving_mul_left mass a, hs i hi, ha⟩

end Q484.Local
