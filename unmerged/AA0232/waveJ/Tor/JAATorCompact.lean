import JZTorCompact

open MeasureTheory
namespace Q484.Local

theorem fwFiniteChartMass {X I : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (V : I → Set X)
    (cost : I → ℝ) (s : Finset I) (S : Set X)
    (cover : ∀ x ∈ S, ∃ i ∈ s, x ∈ V i)
    (bound : ∀ i ∈ s, (μ (S ∩ V i)).toReal ≤ cost i) :
    (μ S).toReal ≤ ∑ i ∈ s, cost i := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty =>
    have h : S = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨i, hi, _⟩ := cover x hx
      exact Finset.notMem_empty i hi
    simp [h]
  | @insert i s hi ih =>
    have rest : (μ (S \ V i)).toReal ≤ ∑ j ∈ s, cost j := by
      apply ih
      · intro x hx
        obtain ⟨j, hj, hxj⟩ := cover x hx.1
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact (hx.2 hxj).elim
        · exact ⟨j, hj, hxj⟩
      · intro j hj
        refine le_trans ?_ (bound j (Finset.mem_insert_of_mem hj))
        exact ENNReal.toReal_mono (measure_ne_top μ _)
          (measure_mono fun _ hx => ⟨hx.1.1, hx.2⟩)
    have sub : S ⊆ (S ∩ V i) ∪ (S \ V i) := by
      intro x hx
      by_cases h : x ∈ V i
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have le := (measure_mono (μ := μ) sub).trans (measure_union_le _ _)
    have realLe := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) le
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at realLe
    rw [Finset.sum_insert hi]
    exact realLe.trans (add_le_add (bound i (Finset.mem_insert_self _ _)) rest)

theorem fwFixedSectionRate {X I : Type} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (B : Set X) (hb : IsCompact B)
    (hne : B.Nonempty) (V : I → Set X) (hv : ∀ i, IsOpen (V i))
    (cover : ∀ x ∈ B, ∃ i, x ∈ V i)
    (norm : X → ℝ) (ε C : I → ℝ) (he : ∀ i, 0 < ε i) (hc : ∀ i, 0 ≤ C i)
    (localBound : ∀ i, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ ({x | x ∈ B ∧ norm x ≤ t} ∩ V i)).toReal ≤ C i * t ^ (ε i)) :
    ∃ a D : ℝ, 0 < a ∧ 0 ≤ D ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ {x | x ∈ B ∧ norm x ≤ t}).toReal ≤ D * t ^ a := by
  obtain ⟨s, hs⟩ := fwChartCompact B hb V hv cover
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi, _⟩ := hs x hx
  have nonempty : s.Nonempty := ⟨i, hi⟩
  have power := fwChartPower s nonempty ε C (fun j _ => he j) (fun j _ => hc j)
  refine ⟨s.inf' nonempty ε, ∑ j ∈ s, C j, (power 1 zero_lt_one le_rfl).1,
    Finset.sum_nonneg (fun j _ => hc j), ?_⟩
  intro t ht ht1
  refine le_trans ?_ (power t ht ht1).2
  exact fwFiniteChartMass μ V (fun j => C j * t ^ (ε j)) s
    {y | y ∈ B ∧ norm y ≤ t} (fun y hy => hs y hy.1)
    (fun j _ => localBound j t ht ht1)

theorem fwFiberSectionRate {P X I : Type} [TopologicalSpace P] [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set P) (B : Set X) (ha : IsCompact A) (hb : IsCompact B)
    (hne : A.Nonempty) (hnb : B.Nonempty)
    (U : I → Set P) (V : I → Set X)
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (h : ∀ p ∈ A, ∀ x ∈ B, ∃ i, p ∈ U i ∧ x ∈ V i)
    (norm : P → X → ℝ) (ε C : I → ℝ) (he : ∀ i, 0 < ε i) (hc : ∀ i, 0 ≤ C i)
    (localBound : ∀ p ∈ A, ∀ i, p ∈ U i → ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ ({x | x ∈ B ∧ norm p x ≤ t} ∩ V i)).toReal ≤ C i * t ^ (ε i)) :
    ∃ a D : ℝ, 0 < a ∧ 0 ≤ D ∧ ∀ p ∈ A, ∀ t : ℝ, 0 < t → t ≤ 1 →
      (μ {x | x ∈ B ∧ norm p x ≤ t}).toReal ≤ D * t ^ a := by
  classical
  apply fwCompactFiberRate A B ha hb hne hnb U V hu hv h ε C he hc
    (fun p t => (μ {x | x ∈ B ∧ norm p x ≤ t}).toReal)
  intro p hp s cover t ht ht1
  apply fwFiniteChartMass μ (fun i => if p ∈ U i then V i else ∅)
    (fun i => C i * t ^ (ε i)) s {x | x ∈ B ∧ norm p x ≤ t}
  · intro x hx
    obtain ⟨i, hi, hpi, hxi⟩ := cover x hx.1
    exact ⟨i, hi, by simpa only [if_pos hpi] using hxi⟩
  · intro i _
    by_cases hpi : p ∈ U i
    · simpa only [if_pos hpi] using localBound p hp i hpi t ht ht1
    · simp only [if_neg hpi, Set.inter_empty, measure_empty, ENNReal.toReal_zero]
      exact mul_nonneg (hc i) (Real.rpow_nonneg ht.le _)

end Q484.Local
