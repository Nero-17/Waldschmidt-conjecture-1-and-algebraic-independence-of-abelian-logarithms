import JXTorLocal

namespace Q484.Local

theorem fwCompactFiberCharts {P X I : Type} [TopologicalSpace P] [TopologicalSpace X]
    (A : Set P) (B : Set X) (ha : IsCompact A) (hb : IsCompact B)
    (hne : A.Nonempty) (hnb : B.Nonempty)
    (U : I → Set P) (V : I → Set X)
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (h : ∀ p ∈ A, ∀ x ∈ B, ∃ i, p ∈ U i ∧ x ∈ V i) :
    ∃ s : Finset I, s.Nonempty ∧
      ∀ p ∈ A, ∀ x ∈ B, ∃ i ∈ s, p ∈ U i ∧ x ∈ V i := by
  obtain ⟨s, hs⟩ := fwChartCompact (A ×ˢ B) (ha.prod hb)
    (fun i => U i ×ˢ V i) (fun i => (hu i).prod (hv i))
    (fun z hz => h z.1 hz.1 z.2 hz.2)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx⟩ := hnb
  obtain ⟨i, hi, _⟩ := hs (p, x) ⟨hp, hx⟩
  exact ⟨s, ⟨i, hi⟩, fun q hq y hy => hs (q, y) ⟨hq, hy⟩⟩

theorem fwCompactFiberRate {P X I : Type} [TopologicalSpace P] [TopologicalSpace X]
    (A : Set P) (B : Set X) (ha : IsCompact A) (hb : IsCompact B)
    (hne : A.Nonempty) (hnb : B.Nonempty)
    (U : I → Set P) (V : I → Set X)
    (hu : ∀ i, IsOpen (U i)) (hv : ∀ i, IsOpen (V i))
    (h : ∀ p ∈ A, ∀ x ∈ B, ∃ i, p ∈ U i ∧ x ∈ V i)
    (ε C : I → ℝ) (he : ∀ i, 0 < ε i) (hc : ∀ i, 0 ≤ C i)
    (mass : P → ℝ → ℝ)
    (bound : ∀ (p : P), p ∈ A → ∀ s : Finset I,
      (∀ x ∈ B, ∃ i ∈ s, p ∈ U i ∧ x ∈ V i) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → mass p t ≤ ∑ i ∈ s, C i * t ^ (ε i)) :
    ∃ a D : ℝ, 0 < a ∧ 0 ≤ D ∧
      ∀ p ∈ A, ∀ t : ℝ, 0 < t → t ≤ 1 → mass p t ≤ D * t ^ a := by
  obtain ⟨s, hs, cover⟩ := fwCompactFiberCharts A B ha hb hne hnb U V hu hv h
  have power := fwChartPower s hs ε C (fun i _ => he i) (fun i _ => hc i)
  refine ⟨s.inf' hs ε, ∑ i ∈ s, C i, (power 1 zero_lt_one le_rfl).1,
    Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro p hp t ht ht1
  exact (bound p hp s (cover p hp) t ht ht1).trans (power t ht ht1).2

end Q484.Local
