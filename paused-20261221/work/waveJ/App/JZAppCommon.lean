import JQAppAvoid

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics
open scoped Classical

open Q484.Stopping Real
theorem rectangularFiniteGridCountAndAvoid {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      (∀ (b : ℂ), b.im ≠ 0 → ∀ d : ℕ, ∃ K : ℝ, 0 < K ∧
        ∀ᶠ t in atTop, ∀ (N : ℕ) [NeZero (m t)] [NeZero N] (hm : m t ∣ N),
          N ≤ (m t)^d →
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          let S := rectSubgroup hm H
          (∀ x, x ∈ rectLattice H ↔
            ∃! c : Fin 5 → ℤ, ∀ k, x k = ∑ j, c j * rectFive H j k) ∧
          (rectLattice H).map (rectReduce N) = rectSpace H N ∧
          S.index = m t ∧ (S ⊔ (rectLattice H).map (rectReduce N)).index = m t ∧
          (∀ z : ℂ, let v := sepZ (2*Real.pi*Complex.I) z -
              ((z^2 + H*z)/(1+H)) • sepZ (2*Real.pi*Complex.I) 1
            (fun k : (Fin 3 × Fin 3) => v k.1 k.2) ∈ Submodule.span ℂ
              (Set.range fun j k => (rectFive H j k : ℂ))) ∧
          (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) = (H : ℝ) ∧
          (∀ shift : ℝ, shift ≤ 1/50 →
            ((2:ℝ) ^ Real.sqrt (log (m t) / log 2)) ^ ((1:ℝ)/4 + shift) *
              (∏ j, ‖fun k => (rectFive H j k : ℝ)‖) ≤
              ((S ⊔ (rectLattice H).map (rectReduce N)).index : ℝ)) ∧
          (∀ [Fintype S],
            let A := sampleJets (latticePair S)
              (latticeNode (fun i : (Fin 3 × Fin 3) => sepZ (2*Real.pi*Complex.I) b i.1 i.2)) (m t)
            ∃ T : Matrix (Multiplicative ((Fin 3 × Fin 3) → ZMod N)) (Multiplicative S × Fin (m t)) ℂ,
              T * A = 1 ∧ A * T = 1 ∧
              ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤
                Real.exp (K * (m t * log (m t))) ∧
              ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤
                Real.exp (K * (m t * log (m t))))) ∧
      ∀ (I : Type) (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (s : Finset I) (d : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        let bad := fun t => (grid t).filter fun z => ∃ i ∈ s, appASamplePass (κ i) (m t) z
        ((fun t => ((bad t).card : ℝ)) =o[atTop] (fun t => (m t : ℝ))) ∧
        ((∀ᶠ t in atTop, (bad t).card < (grid t).card) →
          ∃ z : ℕ → ℤ, ∀ᶠ t in atTop,
            z t ∈ grid t ∧ ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) (z t)) := by
  classical
  obtain ⟨m, hm, hcop, hrect, hall⟩ := appA_sample_join hp
  refine ⟨m, hm, hcop, hrect, ?_⟩
  intro I κ _ _ s d grid hg
  let bad (r : Finset I) (t : ℕ) :=
    (grid t).filter fun z => ∃ i ∈ r, appASamplePass (κ i) (m t) z
  constructor
  · change (fun t => ((bad s t).card : ℝ)) =o[atTop] (fun t => (m t : ℝ))
    induction s using Finset.induction_on with
    | empty =>
      apply Asymptotics.IsLittleO.of_bound
      intro c hc
      exact Eventually.of_forall fun t => by
        have hzero : bad ∅ t = ∅ := by ext z; simp [bad]
        rw [hzero, Finset.card_empty, Nat.cast_zero, norm_zero]
        exact mul_nonneg hc.le (norm_nonneg _)
    | @insert i s hi ih =>
      apply Asymptotics.IsLittleO.of_bound
      intro c hc
      filter_upwards [ih.bound (half_pos hc), (hall (κ i) d grid hg).bound (half_pos hc)]
        with t hrest hone
      let a := (grid t).filter (appASamplePass (κ i) (m t))
      have hsub : bad (insert i s) t ⊆ a ∪ bad s t := by
        intro z hz
        obtain ⟨hzGrid, j, hj, hpass⟩ := Finset.mem_filter.mp hz
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hzGrid, hpass⟩))
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hzGrid, j, hj, hpass⟩))
      have hcard : ((bad (insert i s) t).card : ℝ) ≤ (a.card : ℝ) + ((bad s t).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      change ‖(a.card : ℝ)‖ ≤ _ at hone
      simp only [Real.norm_eq_abs, Nat.abs_cast] at hrest hone ⊢
      linarith
  · intro hs
    have hn : ∀ᶠ t in atTop, ∃ z ∈ grid t, ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) z := by
      filter_upwards [hs] with t ht
      by_contra! h
      apply (not_le_of_gt ht)
      apply Finset.card_le_card
      intro z hz
      exact Finset.mem_filter.mpr ⟨hz, h z hz⟩
    let P := fun t z => z ∈ grid t ∧ ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) z
    refine ⟨fun t => if h : ∃ z, P t z then Classical.choose h else 0, ?_⟩
    filter_upwards [hn] with t ht
    have h : ∃ z, P t z := ht
    rw [dif_pos h]
    exact Classical.choose_spec h

#print axioms rectangularFiniteGridCountAndAvoid
end Q484.Unnumbered20

