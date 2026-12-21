import JABTorCompact
import JTTorVolume

open MeasureTheory
namespace Q484.Local

-- The two sections on a conjugate model may have unrelated Weierstrass charts.
theorem fwJointTubeAllScales {X I J : Type} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (B : Set X) (hb : IsCompact B) (hne : B.Nonempty)
    (V : I → Set X) (W : J → Set X)
    (hv : ∀ i, IsOpen (V i)) (hw : ∀ j, IsOpen (W j))
    (cv : ∀ x ∈ B, ∃ i, x ∈ V i) (cw : ∀ x ∈ B, ∃ j, x ∈ W j)
    (f g : X → ℝ) (a C : I → ℝ) (b D : J → ℝ)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ C i)
    (hd : ∀ j, 0 < b j) (he : ∀ j, 0 ≤ D j)
    (hf : ∀ i, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ ({x | x ∈ B ∧ f x ≤ t} ∩ V i)).toReal ≤ C i * t ^ (a i))
    (hg : ∀ j, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ ({x | x ∈ B ∧ g x ≤ t} ∩ W j)).toReal ≤ D j * t ^ (b j)) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 < t →
      (μ {x | x ∈ B ∧ (f x ≤ t ∨ g x ≤ t)}).toReal ≤ K * t ^ ε := by
  obtain ⟨ε, K, hε, hK, small⟩ :=
    fwTwoSectionCompactRate μ B hb hne V W hv hw cv cw f g a C b D ha hc hd he hf hg
  refine ⟨ε, K + (μ B).toReal, hε, add_nonneg hK ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  rw [add_mul]
  by_cases h : t ≤ 1
  · exact (small t ht h).trans (le_add_of_nonneg_right
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ht.le ε)))
  · have mono : {x | x ∈ B ∧ (f x ≤ t ∨ g x ≤ t)} ⊆ B := fun _ hx => hx.1
    refine (ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono mono)).trans ?_
    exact (le_mul_of_one_le_right ENNReal.toReal_nonneg
      (Real.one_le_rpow (le_of_not_ge h) hε.le)).trans
      (le_add_of_nonneg_left (mul_nonneg hK (Real.rpow_nonneg ht.le ε)))

-- The cell oscillation allowance is shared by the two sections.
theorem fwJointTubeGridFraction {X Index : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (B : Set X) (f g : X → ℝ)
    (ε K : ℝ) (bound : ∀ t : ℝ, 0 < t →
      (μ {x | x ∈ B ∧ (f x ≤ t ∨ g x ≤ t)}).toReal ≤ K * t ^ ε)
    (N m : ℕ) (hn : 0 < N) (hm : 0 < m) (L : ℝ) (hl : 0 ≤ L)
    (T : Finset Index) (point : Index → X) (cell : Index → Set X)
    (hd : Set.PairwiseDisjoint (↑T : Set Index) cell)
    (hs : ∀ i ∈ T, MeasurableSet (cell i))
    (hv : ∀ i ∈ T, (μ (cell i)).toReal = 1 / (m : ℝ))
    (bad : ∀ i ∈ T, f (point i) ≤ 1 / (N : ℝ) ∨ g (point i) ≤ 1 / (N : ℝ))
    (osc : ∀ i ∈ T, ∀ x ∈ cell i, x ∈ B ∧
      f x ≤ f (point i) + L / (N : ℝ) ∧ g x ≤ g (point i) + L / (N : ℝ)) :
    (T.card : ℝ) / m ≤ (K * (1 + L) ^ ε) * (N : ℝ) ^ (-ε) := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hL : 0 < 1 + L := add_pos_of_pos_of_nonneg zero_lt_one hl
  have sub : (⋃ i ∈ T, cell i) ⊆
      {x | x ∈ B ∧ (f x ≤ (1 + L) / (N : ℝ) ∨ g x ≤ (1 + L) / (N : ℝ))} := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
    obtain ⟨hxB, hf, hg⟩ := osc i hit x hxi
    refine ⟨hxB, ?_⟩
    rw [add_div]
    rcases bad i hit with h | h
    · exact Or.inl (hf.trans (add_le_add h le_rfl))
    · exact Or.inr (hg.trans (add_le_add h le_rfl))
  have vol := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono sub)).trans
    (bound _ (div_pos hL hn'))
  rw [Real.div_rpow hL.le hn'.le, div_eq_mul_inv, ← Real.rpow_neg hn'.le, ← mul_assoc] at vol
  exact (div_le_iff₀ (by exact_mod_cast hm : (0 : ℝ) < m)).mpr
    (fwCellVolume_card μ T cell hd hs m hm hv _ vol)

end Q484.Local
