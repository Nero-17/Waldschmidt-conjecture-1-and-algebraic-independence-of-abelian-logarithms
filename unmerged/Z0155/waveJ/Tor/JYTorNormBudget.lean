import JVTorNorm
import JTTorCoset
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MeasureTheory
open scoped NNReal Classical CategoryTheory.MonObj
namespace Q484.Local

theorem fwArchCosetNormBudget {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)] (hN : 0 < N)
    {I X E : Type} [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]
    (mass : Measure X) [IsFiniteMeasure mass]
    (b : I → (Over.mk s ⟶ A.variety)) (center : (Over.mk s ⟶ A.variety) → X)
    (f : X → E) {M : ℝ≥0} (hl : LipschitzWith M f)
    {D C ε : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hvol : ∀ t : ℝ, 0 < t → (mass {y | ‖f y‖ ≤ t}).toReal ≤ C * t ^ ε)
    (hm : 0 < Fintype.card (fwPointKernel A s N))
    (cell : I → (Over.mk s ⟶ A.variety) → Set X)
    (hd : ∀ j, Set.PairwiseDisjoint
      (↑(fwCosetLow A s N (b j) (fun x => ‖f (center x)‖)) : Set (Over.mk s ⟶ A.variety)) (cell j))
    (hcell : ∀ j, ∀ x ∈ fwCosetLow A s N (b j) (fun x => ‖f (center x)‖),
      MeasurableSet (cell j x) ∧
      (mass (cell j x)).toReal = 1 / (Fintype.card (fwPointKernel A s N) : ℝ) ∧
      ∀ y ∈ cell j x, dist y (center x) ≤ D / N) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (b j) (fun x => ‖f (center x)‖)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤
        C * (1 + (M : ℝ) * D) ^ ε * (N : ℝ) ^ (-ε) := by
  refine fwCosetLow_bound A s N b (fun _ x => ‖f (center x)‖) _ (by positivity) ?_
  intro j
  refine fw_norm_grid_card mass _ (cell j) (hd j) (fun x hx => (hcell j x hx).1)
    _ hm (fun x hx => (hcell j x hx).2.1) center f hl hN hC hD ?_
    (fun x hx => (hcell j x hx).2.2) hvol
  intro x hx
  exact ((fwCosetLow_mem A s N (b j) (fun z => ‖f (center z)‖) x).mp hx).2

end Q484.Local
