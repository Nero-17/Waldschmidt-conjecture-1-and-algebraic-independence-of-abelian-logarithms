import JSTorArch
import Mathlib.MeasureTheory.Measure.Real
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal
namespace Q484.Local

theorem fwCellVolume_card {Index X : Type*} [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass] (T : Finset Index) (cell : Index → Set X)
    (hdis : Set.PairwiseDisjoint (↑T : Set Index) cell)
    (hmeas : ∀ i ∈ T, MeasurableSet (cell i))
    (m : ℕ) (hm : 0 < m) (hvol : ∀ i ∈ T, (mass (cell i)).toReal = 1 / (m : ℝ))
    (r : ℝ) (hbound : (mass (⋃ i ∈ T, cell i)).toReal ≤ r) :
    (T.card : ℝ) ≤ r * m := by
  rw [measure_biUnion_finset hdis hmeas, ENNReal.toReal_sum
    (fun i _ => measure_ne_top mass (cell i))] at hbound
  rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc,
    mul_one] at hbound
  exact (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mp hbound

variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)]

theorem fwArchBad_volume {Idx X : Type} [MeasurableSpace X]
    (mass : Measure X) [IsFiniteMeasure mass]
    (b : Idx → (Over.mk s ⟶ A.variety))
    (height : Idx → (Over.mk s ⟶ A.variety) → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hm : 0 < Fintype.card (fwPointKernel A s N))
    (h : ∀ j, ∃ (T : Finset (Over.mk s ⟶ A.variety))
        (cell : (Over.mk s ⟶ A.variety) → Set X),
      (∀ x : Over.mk s ⟶ A.variety, x ^ N = b j ^ N →
        height j x ≤ 1 / (N : ℝ) → x ∈ T) ∧
      Set.PairwiseDisjoint (↑T : Set (Over.mk s ⟶ A.variety)) cell ∧
      (∀ i ∈ T, MeasurableSet (cell i)) ∧
      (∀ i ∈ T, (mass (cell i)).toReal = 1 / (Fintype.card (fwPointKernel A s N) : ℝ)) ∧
      (mass (⋃ i ∈ T, cell i)).toReal ≤ r) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (b j) (height j)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤ r := by
  apply fwArchBad_bound A s N b height r hr
  intro j
  obtain ⟨T, cell, hcover, hd, hs, hv, hu⟩ := h j
  exact ⟨T, hcover, fwCellVolume_card mass T cell hd hs _ hm hv r hu⟩
end Q484.Local
