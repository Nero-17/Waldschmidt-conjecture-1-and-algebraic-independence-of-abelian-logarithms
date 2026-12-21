import JUTorCell
import JQTorRows
open MeasureTheory
open scoped NNReal
namespace Q484.Local

theorem fw_norm_grid_card {Index X E : Type} [PseudoMetricSpace X] [MeasurableSpace X]
    [SeminormedAddCommGroup E] (mass : Measure X) [IsFiniteMeasure mass]
    (T : Finset Index) (cell : Index → Set X)
    (hd : Set.PairwiseDisjoint (↑T : Set Index) cell)
    (hs : ∀ i ∈ T, MeasurableSet (cell i))
    (m : ℕ) (hm : 0 < m) (hv : ∀ i ∈ T, (mass (cell i)).toReal = 1 / (m : ℝ))
    (center : Index → X) (s : X → E) {K : ℝ≥0} (hl : LipschitzWith K s)
    {D C ε : ℝ} {N : ℕ} (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcenter : ∀ i ∈ T, ‖s (center i)‖ ≤ 1 / (N : ℝ))
    (hdiam : ∀ i ∈ T, ∀ y ∈ cell i, dist y (center i) ≤ D / N)
    (hvol : ∀ t : ℝ, 0 < t → (mass {y | ‖s y‖ ≤ t}).toReal ≤ C * t ^ ε) :
    (T.card : ℝ) ≤ C * (1 + (K : ℝ) * D) ^ ε * (N : ℝ) ^ (-ε) * m := by
  apply fwThickenedSublevelCount hN hC K.property hD
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < 1 / (N : ℝ) + (K : ℝ) * (D / N) :=
    add_pos_of_pos_of_nonneg (one_div_pos.mpr hn)
      (mul_nonneg K.property (div_nonneg hD hn.le))
  refine fw_cell_sublevel_card mass T cell hd hs m hm hv center (fun z => ‖s z‖)
    K.property ?_ hcenter hdiam (hvol _ hp)
  intro x y
  exact (norm_sub_norm_le (s y) (s x)).trans (by
    rw [← dist_eq_norm]
    exact hl.dist_le_mul y x)

theorem fw_ratio_row_sublevel {Row Grid : Type} [Fintype Row] [Fintype Grid]
    [Nonempty Row] [Nonempty Grid] {n : ℕ}
    (v : Row ≃ (Fin (n + 1) → Grid)) (i : Fin (n + 1))
    (f : Grid → ℝ) (t : ℝ) :
    ((Finset.univ.filter (fun r => f (v r i) ≤ t)).card : ℝ) / Fintype.card Row =
      ((Finset.univ.filter (fun x => f x ≤ t)).card : ℝ) / Fintype.card Grid := by
  apply (div_eq_div_iff
    (show (Fintype.card Row : ℝ) ≠ 0 by exact_mod_cast (Fintype.card_pos (α := Row)).ne')
    (show (Fintype.card Grid : ℝ) ≠ 0 by exact_mod_cast (Fintype.card_pos (α := Grid)).ne')).2
  exact_mod_cast fw_row_filter_cross v i (fun x => f x ≤ t)
end Q484.Local
