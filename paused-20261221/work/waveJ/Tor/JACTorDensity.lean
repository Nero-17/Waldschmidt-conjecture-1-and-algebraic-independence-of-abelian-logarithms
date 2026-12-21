import JTTorVolume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
namespace Q484.Local

-- Real period coordinates for a complex torus of dimension g use d = 2*g.
theorem fw_torus_param (d : ℕ) (a : Fin d → ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => fun i => (x i : UnitAddCircle))
      (Measure.pi (fun i => (volume : Measure ℝ).restrict (Set.Ioc (a i) (a i + 1))))
      (volume : Measure (Fin d → UnitAddCircle)) := by
  exact measurePreserving_pi
    (fun i : Fin d => (volume : Measure ℝ).restrict (Set.Ioc (a i) (a i + 1)))
    (fun _ : Fin d => (volume : Measure UnitAddCircle))
    (f := fun _ : Fin d => fun x : ℝ => (x : UnitAddCircle))
    (fun i => UnitAddCircle.measurePreserving_mk (a i))

theorem fw_torus_grid_bound {d : ℕ} (a : Fin d → ℝ)
    {I : Type} (T : Finset I) (cell : I → Set (Fin d → UnitAddCircle))
    (hd : Set.PairwiseDisjoint (↑T : Set I) cell)
    (hs : ∀ i ∈ T, MeasurableSet (cell i))
    (m : ℕ) (hm : 0 < m)
    (hv : ∀ i ∈ T, (volume (cell i)).toReal = 1 / (m : ℝ))
    (S : Set (Fin d → UnitAddCircle)) (hS : MeasurableSet S)
    (hsub : (⋃ i ∈ T, cell i) ⊆ S) (r : ℝ)
    (hb : ((Measure.pi (fun i : Fin d =>
      (volume : Measure ℝ).restrict (Set.Ioc (a i) (a i + 1))))
      ((fun x : Fin d → ℝ => fun i => (x i : UnitAddCircle)) ⁻¹' S)).toReal ≤ r) :
    (T.card : ℝ) ≤ r * m := by
  rw [(fw_torus_param d a).measure_preimage hS.nullMeasurableSet] at hb
  exact fwCellVolume_card volume T cell hd hs m hm hv r
    ((ENNReal.toReal_mono (measure_ne_top volume S) (measure_mono hsub)).trans hb)

end Q484.Local
