import JAATorSource
import JQTorTail

open MeasureTheory
open scoped NNReal Classical
namespace Q484.Local

/- Lines 866 and 920. The analytic volume estimate and the equal-volume
cells remain inputs. This removes the separate integer grid count and
the independence bound for a specified injection of draw positions. -/
theorem fwSectionSpecifiedDraws
    {Row Grid X E : Type} [Fintype Row] [Fintype Grid] [Nonempty Grid]
    [PseudoMetricSpace X] [MeasurableSpace X] [SeminormedAddCommGroup E]
    {n k draws : ℕ} (v : Row ≃ (Fin (n + 1) → Grid))
    (e : Fin k ↪ Fin draws) (i : Fin (n + 1))
    (mass : Measure X) [IsFiniteMeasure mass] (cell : Grid → Set X)
    (hd : Set.PairwiseDisjoint Set.univ cell)
    (hs : ∀ x, MeasurableSet (cell x))
    (hv : ∀ x, (mass (cell x)).toReal = 1 / (Fintype.card Grid : ℝ))
    (center : Grid → X) (s : X → E) {K : ℝ≥0} (hl : LipschitzWith K s)
    {D C ε : ℝ} {N : ℕ} (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdiam : ∀ x, ∀ y ∈ cell x, dist y (center x) ≤ D / N)
    (hvol : ∀ t : ℝ, 0 < t → (mass {y | ‖s y‖ ≤ t}).toReal ≤ C * t ^ ε) :
    Fintype.card Grid ^ k * (Finset.univ.filter (fun x : Fin draws → Row =>
      ∀ j, ‖s (center (v (x (e j)) i))‖ ≤ 1 / (N : ℝ))).card ≤
      ⌊C * (1 + (K : ℝ) * D) ^ ε * (N : ℝ) ^ (-ε) * Fintype.card Grid⌋₊ ^ k *
        Fintype.card (Fin draws → Row) := by
  have h := fw_norm_grid_card mass
    (Finset.univ.filter (fun x => ‖s (center x)‖ ≤ 1 / (N : ℝ))) cell
    (fun {a} _ {b} _ hne => hd (Set.mem_univ a) (Set.mem_univ b) hne) (fun x _ => hs x)
    (Fintype.card Grid) Fintype.card_pos (fun x _ => hv x) center s hl hN hC hD
    (fun _ hx => (Finset.mem_filter.mp hx).2) (fun x _ => hdiam x) hvol
  have hb := fwSingleSectionGridFloor (fun x => ‖s (center x)‖) N
    (C * (1 + (K : ℝ) * D) ^ ε) ε h
  refine fwMarkedSample_tail v e i (fun x => ‖s (center x)‖ ≤ 1 / (N : ℝ)) ?_
  rw [Nat.mul_comm (Fintype.card Grid)]
  exact Nat.mul_le_mul_right _ hb

end Q484.Local
