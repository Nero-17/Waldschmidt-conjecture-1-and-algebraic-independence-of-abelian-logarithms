import JAppGrid

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics
open scoped Classical

open Q484.Stopping Real
theorem rectangularFiniteGridAvoid {p : ℕ} (hp : p.Prime) :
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
        ∀ c : ℝ, 0 < c →
        (∀ᶠ t in atTop, c * (m t : ℝ) ≤ ((grid t).card : ℝ)) →
        ∃ z : ℕ → ℤ, ∀ᶠ t in atTop,
          z t ∈ grid t ∧ ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) (z t) := by
  classical
  obtain ⟨m, hm, hcop, hrect, hall⟩ := appA_sample_join hp
  refine ⟨m, hm, hcop, hrect, ?_⟩
  intro I κ _ _ s
  induction s using Finset.induction_on with
  | empty =>
    intro d grid hg c hc hs
    have hn : ∀ᶠ t in atTop, (grid t).Nonempty := by
      filter_upwards [hs, hm.eventually (eventually_gt_atTop (0 : ℝ))] with t ht hp'
      have hpos := lt_of_lt_of_le (mul_pos hc hp') ht
      exact Finset.card_pos.mp (by exact_mod_cast hpos)
    refine ⟨fun t => if h : (grid t).Nonempty then Classical.choose h else 0, ?_⟩
    filter_upwards [hn] with t ht
    simp only [dif_pos ht]
    exact ⟨Classical.choose_spec ht, by simp⟩
  | @insert i s hi ih =>
    intro d grid hg c hc hs
    let bad (t : ℕ) := (grid t).filter (appASamplePass (κ i) (m t))
    have hbad : (fun t => ((bad t).card : ℝ)) =o[atTop] (fun t => (m t : ℝ)) := by
      unfold bad
      exact hall (κ i) d grid hg
    have hbound : ∀ᶠ t in atTop, ∀ z ∈ grid t \ bad t, |(z : ℝ)| ≤ (m t : ℝ)^d := by
      filter_upwards [hg] with t ht
      exact fun z hz => ht z (Finset.mem_sdiff.mp hz).1
    have hsize : ∀ᶠ t in atTop, c / 2 * (m t : ℝ) ≤ ((grid t \ bad t).card : ℝ) := by
      filter_upwards [hs, hbad.bound (half_pos hc)] with t ht hb
      simp only [Real.norm_eq_abs, Nat.abs_cast] at hb
      have he : ((grid t \ bad t).card : ℝ) + ((bad t).card : ℝ) = ((grid t).card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card
          (show bad t ⊆ grid t from Finset.filter_subset _ _)
      linarith
    obtain ⟨z, hz⟩ := ih d (fun t => grid t \ bad t) hbound (c / 2) (half_pos hc) hsize
    refine ⟨z, ?_⟩
    filter_upwards [hz] with t ht
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp ht.1
    refine ⟨hmem, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact fun h => hnot (Finset.mem_filter.mpr ⟨hmem, h⟩)
    · exact ht.2 j hj


#print axioms rectangularFiniteGridAvoid
end Q484.Unnumbered20
