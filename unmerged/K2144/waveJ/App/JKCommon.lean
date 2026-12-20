import JAppScale


namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics Real
open scoped Classical

theorem commonIndexNinthAndAvoid {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        ((fun t => ((grid t).filter (fun z =>
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          Nonempty (SublatticeSideTest κ (m t) z H) ∨
          ∃ x : SmallNode κ (m t) z H,
            x.B ^ 9 < (x.S.map x.g.toAddMonoidHom ⊔ x.T).index)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ))) ∧
        ∀ c : ℝ, 0 < c →
        (∀ᶠ t in atTop, c * (m t : ℝ) ≤ ((grid t).card : ℝ)) →
        ∃ z : ℕ → ℤ, ∀ᶠ t in atTop,
          z t ∈ grid t ∧ ¬ appASamplePass κ (m t) (z t) := by
  obtain ⟨m, hm, hcop, hall⟩ := appA_common_exceptional hp
  refine ⟨m, hm, hcop, ?_⟩
  intro κ _ _ d grid hg
  constructor
  · apply hall κ d grid _ hg
    filter_upwards with t
    intro z _ h
    rcases h with hs | ⟨x, hx⟩
    · exact Or.inl hs
    · exact fwPassOfIndexNinth x hx
  intro c hc hsize
  have count : (fun t => ((grid t).filter (appASamplePass κ (m t))).card : ℕ → ℝ)
      =o[atTop] (fun t => (m t : ℝ)) := by
    apply hall κ d grid _ hg
    filter_upwards with t
    intro z _ h
    exact h
  have good : ∀ᶠ t in atTop, ∃ z ∈ grid t, ¬ appASamplePass κ (m t) z := by
    filter_upwards [count.bound (half_pos hc), hsize,
      hm.eventually (eventually_gt_atTop (0 : ℝ))] with t ht hs hpos
    by_contra! h
    have heq : (grid t).filter (appASamplePass κ (m t)) = grid t := by
      ext z
      exact Finset.mem_filter.trans ⟨fun hz => hz.1, fun hz => ⟨hz, h z hz⟩⟩
    simp only [heq, Real.norm_eq_abs, Nat.abs_cast] at ht
    exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hc) hpos)) (hs.trans ht)
  classical
  refine ⟨fun t => if h : ∃ z ∈ grid t, ¬ appASamplePass κ (m t) z then
    Classical.choose h else 0, ?_⟩
  filter_upwards [good] with t ht
  simp only [dif_pos ht]
  exact Classical.choose_spec ht

#print axioms commonIndexNinthAndAvoid
end Q484.Unnumbered20
