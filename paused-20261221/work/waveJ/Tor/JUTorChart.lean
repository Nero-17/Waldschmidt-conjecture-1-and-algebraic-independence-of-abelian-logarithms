import JTTorCharts
import JTTorCellBudget

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

theorem fwCosetChartBudget {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)] (hN : 0 < N)
    {Idx Index : Type} (b : Idx → (Over.mk s ⟶ A.variety))
    (f : Idx → (Over.mk s ⟶ A.variety) → ℝ)
    (charts : Finset Index) (piece : Idx → Index → Finset (Over.mk s ⟶ A.variety))
    (c : Index → ℝ) {M D ε : ℝ} (hc : ∀ i ∈ charts, 0 ≤ c i)
    (hM : 0 ≤ M) (hD : 0 ≤ D)
    (cover : ∀ j (t : fwPointKernel A s N), f j (t.val * b j) ≤ 1 / (N : ℝ) →
      ∃ i ∈ charts, t.val * b j ∈ piece j i)
    (estimate : ∀ j, ∀ i ∈ charts, ((piece j i).card : ℝ) ≤
      c i * (1 / (N : ℝ) + M * (D / N)) ^ ε * Fintype.card (fwPointKernel A s N)) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (b j) (f j)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤
        (∑ i ∈ charts, c i) * (1 + M * D) ^ ε * (N : ℝ) ^ (-ε) := by
  apply fwCosetThickBudget A s N hN b f (Finset.sum_nonneg hc) hM hD
  intro j
  rw [mul_assoc]
  apply JTTorCharts.sublevel_cover charts _ (piece j) c
  · intro x hx
    obtain ⟨⟨t, rfl⟩, ht⟩ := (fwCosetLow_mem A s N (b j) (f j) x).mp hx
    exact cover j t ht
  · intro i hi
    rw [← mul_assoc]
    exact estimate j i hi

end Q484.Local
