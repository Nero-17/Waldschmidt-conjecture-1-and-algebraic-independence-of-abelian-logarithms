import JAATorCells
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory
open scoped NNReal Topology
namespace Q484.Local

/- Compactness on pairs gives a single constant before the grid is chosen. -/
theorem fw_global_lipschitz {X E : Type} [MetricSpace X] [CompactSpace X]
    [PseudoMetricSpace E] (s : X → E) (hs : LocallyLipschitz s) :
    ∃ K : ℝ≥0, LipschitzWith K s := by
  have h : ∀ p : X × X, ∃ K : ℝ≥0, ∃ U : Set (X × X), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, dist (s q.1) (s q.2) ≤ (K : ℝ) * dist q.1 q.2 := by
    rintro ⟨x, y⟩
    by_cases e : x = y
    · subst y
      obtain ⟨K, V, hv, hk⟩ := hs x
      obtain ⟨W, hw, ho, hx⟩ := mem_nhds_iff.mp hv
      refine ⟨K, W ×ˢ W, ho.prod ho, ⟨hx, hx⟩, ?_⟩
      intro q hq
      exact hk.dist_le_mul q.1 (hw hq.1) q.2 (hw hq.2)
    · obtain ⟨n, hn⟩ := exists_nat_gt (dist (s x) (s y) / dist x y)
      refine ⟨n, {q | dist (s q.1) (s q.2) < ((n : ℝ≥0) : ℝ) * dist q.1 q.2},
        isOpen_lt ((hs.continuous.comp continuous_fst).dist
          (hs.continuous.comp continuous_snd))
          (continuous_const.mul (continuous_fst.dist continuous_snd)), ?_,
        fun _ hq => le_of_lt hq⟩
      simpa only [Set.mem_setOf_eq, NNReal.coe_natCast] using
        (div_lt_iff₀ (dist_pos.mpr e)).mp hn
  choose K U ho hp hb using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hp p⟩)
  refine ⟨t.sup K, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  obtain ⟨p, hu⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ (x, y)))
  obtain ⟨hi, hq⟩ := Set.mem_iUnion.mp hu
  exact (hb p (x, y) hq).trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (Finset.le_sup hi)) dist_nonneg)

theorem fw_local_kernel_grid_count {X E : Type} [AddCommGroup X] [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [MeasurableAdd X] [SeminormedAddCommGroup E]
    (mass : Measure X) [Measure.IsAddLeftInvariant mass] [IsProbabilityMeasure mass]
    (s : X → E) (hs : LocallyLipschitz s) {D C ε : ℝ} (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hvol : ∀ t : ℝ, 0 < t → (mass {y | ‖s y‖ ≤ t}).toReal ≤ C * t ^ ε) :
    ∃ K : ℝ≥0, ∀ (N : ℕ), 0 < N → ∀ G T : Finset X,
      (∀ x, x ∈ G ↔ N • x = 0) → T ⊆ G → ∀ (a : X) (lift : X → X),
      (∀ x, N • lift x = x) → MeasurableSet (Set.range lift) →
      (∀ i ∈ T, ‖s (a + i)‖ ≤ 1 / (N : ℝ)) →
      (∀ z y, dist (lift z + y) y ≤ D / N) →
      (T.card : ℝ) ≤ C * (1 + (K : ℝ) * D) ^ ε * (N : ℝ) ^ (-ε) * G.card := by
  obtain ⟨K, hk⟩ := fw_global_lipschitz s hs
  refine ⟨K, ?_⟩
  intro N hn G T hg ht a lift hl hb hcenter hdiam
  exact fw_kernel_grid_count mass hn G T hg ht a lift hl hb s hk hc hD hcenter hdiam hvol

end Q484.Local
