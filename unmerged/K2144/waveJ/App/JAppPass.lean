import Q484.Appendix25.ScalePass

namespace Q484.Unnumbered20
open Q484.Tensor Filter Asymptotics Real
open scoped Classical

theorem commonGridAvoidPass {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (d : ℕ) (grid : ℕ → Finset ℤ),
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^d) →
        ∀ c : ℝ, 0 < c →
        (∀ᶠ t in atTop, c * (m t : ℝ) ≤ ((grid t).card : ℝ)) →
        ∃ z : ℕ → ℤ, ∀ᶠ t in atTop,
          z t ∈ grid t ∧ ¬ appASamplePass κ (m t) (z t) := by
  obtain ⟨m, hm, hcop, hall⟩ := appA_common_exceptional hp
  refine ⟨m, hm, hcop, ?_⟩
  intro κ _ _ d grid hg c hc hsize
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

theorem noSmallNodeScaleOnAvoidingSequence {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ → ℕ} {z : ℕ → ℤ}
    (avoid : ∀ᶠ i in atTop, ¬ appASamplePass κ (m i) (z i))
    (p : ∀ i, SmallNode κ (m i) (z i)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m i) / log 2)⌋₊ - 1))
    {D : ℕ → ℝ} (hD : ∀ᶠ i in atTop, 1 < D i)
    (hd : ∀ᶠ i in atTop, D i ≤ (((p i).S.map (p i).g.toAddMonoidHom ⊔ (p i).T).index : ℝ)) :
    ¬ ((fun i => log ((p i).B : ℝ)) =o[atTop] (fun i => log (D i))) := by
  intro hB
  obtain ⟨i, hi, hpass⟩ := (avoid.and (fwScalePass (m := m) (z := z) p hD hd hB)).exists
  exact hi hpass

#print axioms commonGridAvoidPass
#print axioms noSmallNodeScaleOnAvoidingSequence
end Q484.Unnumbered20
