import JAATorDensity

open MeasureTheory
open scoped ENNReal
namespace Q484.Local

-- A fundamental-domain inverse is needed only on the chosen half-open domain.
theorem fw_coordinate_mass {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (mass : Measure X) (base : Measure Y) (domain : Set Y)
    (param : Y → X) (chart : X → Y) (hc : Measurable chart)
    (hp : MeasurePreserving param (base.restrict domain) mass)
    (hinv : ∀ y ∈ domain, chart (param y) = y) :
    mass.map chart = base.restrict domain := by
  ext S hs
  rw [Measure.map_apply hc hs, ← hp.measure_preimage (hc hs).nullMeasurableSet,
    Measure.restrict_apply (hp.measurable (hc hs)), Measure.restrict_apply hs]
  congr 1
  ext y
  by_cases h : y ∈ domain
  · simp [h, hinv y h]
  · simp [h]

theorem fw_coordinate_bad_mass {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (mass : Measure X) (base : Measure Y) (domain : Set Y)
    (param : Y → X) (chart : X → Y) (hc : Measurable chart)
    (hp : MeasurePreserving param (base.restrict domain) mass)
    (hinv : ∀ y ∈ domain, chart (param y) = y)
    (S : Set Y) (hs : MeasurableSet S) (bad : Set X)
    (hsub : bad ⊆ chart ⁻¹' S) :
    mass bad ≤ base S := by
  calc
    mass bad ≤ mass (chart ⁻¹' S) := measure_mono hsub
    _ = mass.map chart S := (Measure.map_apply hc hs).symm
    _ = base (S ∩ domain) := by
      rw [fw_coordinate_mass mass base domain param chart hc hp hinv,
        Measure.restrict_apply hs]
    _ ≤ base S := measure_mono Set.inter_subset_left

end Q484.Local
