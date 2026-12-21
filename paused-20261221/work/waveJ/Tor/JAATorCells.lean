import JZTorCells

open MeasureTheory
open scoped NNReal
namespace Q484.Local

theorem fw_kernel_partition {X : Type} [AddCommGroup X] (N : ℕ)
    (G : Finset X) (hg : ∀ x, x ∈ G ↔ N • x = 0)
    (a : X) (lift : X → X) (hl : ∀ x, N • lift x = x) :
    Set.PairwiseDisjoint (↑G : Set X)
      (fun i => {x | x - (a + i) ∈ Set.range lift}) ∧
    (⋃ i ∈ G, {x | x - (a + i) ∈ Set.range lift}) = Set.univ := by
  constructor
  · intro i hi j hj hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    have huv : u = v := by
      calc
        u = N • (x - (a + i)) := by rw [← hu, hl]
        _ = N • (x - (a + j)) := by
          rw [smul_sub, smul_sub, smul_add, smul_add, (hg i).mp hi, (hg j).mp hj]
        _ = v := by rw [← hv, hl]
    subst v
    exact hij (add_left_cancel (sub_right_inj.mp (hu.symm.trans hv)))
  · apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨x - a - lift (N • (x - a)), Set.mem_iUnion.mpr ⟨?_, ?_⟩⟩
    · exact (hg _).mpr (by rw [smul_sub, hl, sub_self])
    · exact ⟨N • (x - a), by abel⟩

theorem fw_kernel_grid_count {X E : Type} [AddCommGroup X] [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableAdd X] [SeminormedAddCommGroup E]
    (mass : Measure X) [Measure.IsAddLeftInvariant mass] [IsProbabilityMeasure mass]
    {N : ℕ} (hn : 0 < N) (G T : Finset X) (hg : ∀ x, x ∈ G ↔ N • x = 0)
    (ht : T ⊆ G) (a : X) (lift : X → X) (hl : ∀ x, N • lift x = x)
    (hb : MeasurableSet (Set.range lift))
    (s : X → E) {K : ℝ≥0} (hs : LipschitzWith K s)
    {D C ε : ℝ} (hc : 0 ≤ C) (hD : 0 ≤ D)
    (hcenter : ∀ i ∈ T, ‖s (a + i)‖ ≤ 1 / (N : ℝ))
    (hdiam : ∀ z y, dist (lift z + y) y ≤ D / N)
    (hvol : ∀ t : ℝ, 0 < t → (mass {y | ‖s y‖ ≤ t}).toReal ≤ C * t ^ ε) :
    (T.card : ℝ) ≤ C * (1 + (K : ℝ) * D) ^ ε * (N : ℝ) ^ (-ε) * G.card := by
  obtain ⟨hd, hu⟩ := fw_kernel_partition N G hg a lift hl
  refine fw_translated_grid_count mass G T ⟨0, (hg 0).mpr (smul_zero N)⟩ ht
    (fun i => a + i) (Set.range lift) hb hd hu s hs hn hc hD hcenter ?_ hvol
  intro i _ y hy
  obtain ⟨z, hz⟩ := hy
  simpa only [hz, sub_add_cancel] using hdiam z (a + i)

end Q484.Local
