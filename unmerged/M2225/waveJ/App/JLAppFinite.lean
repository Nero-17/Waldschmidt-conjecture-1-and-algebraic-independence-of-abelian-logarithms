import JAppGrid

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics
open scoped Classical

theorem commonFiniteGridAvoid {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (I : Type) (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (s : Finset I) (d : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        ∀ c : ℝ, 0 < c →
        (∀ᶠ t in atTop, c * (m t : ℝ) ≤ ((grid t).card : ℝ)) →
        ∃ z : ℕ → ℤ, ∀ᶠ t in atTop,
          z t ∈ grid t ∧ ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) (z t) := by
  classical
  obtain ⟨m, hm, hcop, hall⟩ := appA_common_exceptional hp
  refine ⟨m, hm, hcop, ?_⟩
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
      apply hall (κ i) d grid _ hg
      filter_upwards with t
      intro z _ h
      exact h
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

theorem initialFiniteGridAvoid {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (I : Type) (κ : I → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
        (s : Finset I), ∃ z : ℕ → ℤ, ∀ᶠ t in atTop,
          0 ≤ z t ∧ z t < (m t : ℤ) ∧ ∀ i ∈ s, ¬ appASamplePass (κ i) (m t) (z t) := by
  obtain ⟨m, hm, hcop, hall⟩ := commonFiniteGridAvoid hp
  refine ⟨m, hm, hcop, ?_⟩
  intro I κ _ _ s
  obtain ⟨z, hz⟩ := hall I κ s 1 (fun t => initialIntegerGrid (m t))
    (Eventually.of_forall fun _ _ h => (initialIntegerGrid_bounds h).2.2)
    1 one_pos (Eventually.of_forall fun t => by simp [initialIntegerGrid_card])
  refine ⟨z, ?_⟩
  filter_upwards [hz] with t ht
  have hb := initialIntegerGrid_bounds ht.1
  exact ⟨hb.1, hb.2.1, ht.2⟩

#print axioms initialFiniteGridAvoid
end Q484.Unnumbered20
