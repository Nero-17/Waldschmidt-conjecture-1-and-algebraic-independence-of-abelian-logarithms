import JZTorRoots

namespace Q484.Local

private theorem fwEnumerateRoots (m : Multiset ℂ) (n : ℕ) (hn : m.card = n) :
    ∃ a : Fin n → ℂ, ∀ z : ℂ, (m.map (z - ·)).prod = ∏ i, (z - a i) := by
  induction m using Multiset.induction_on generalizing n with
  | empty =>
    change 0 = n at hn
    subst n
    exact ⟨fun _ => 0, by simp [Finset.card_univ]⟩
  | @cons x m ih =>
    rw [Multiset.card_cons] at hn
    subst n
    obtain ⟨a, ha⟩ := ih m.card rfl
    refine ⟨Fin.cons x a, ?_⟩
    intro z
    rw [Fin.prod_univ_succ, Multiset.map_cons, Multiset.prod_cons, ha z]
    simp

/-- Each occurrence in the multiset of roots contributes one factor. -/
theorem fwMonicComplexFactors (P : Polynomial ℂ) (hm : P.Monic)
    {n : ℕ} (hn : P.natDegree = n) :
    ∃ a : Fin n → ℂ, ∀ z : ℂ, P.eval z = ∏ i, (z - a i) := by
  have hs : P.Splits := IsAlgClosed.splits P
  obtain ⟨a, ha⟩ := fwEnumerateRoots P.roots n (hs.natDegree_eq_card_roots.symm.trans hn)
  exact ⟨a, fun z => (hs.eval_eq_prod_roots_of_monic hm z).trans (ha z)⟩

theorem fwMonicPreparedCover (P : Polynomial ℂ) (hm : P.Monic)
    {n : ℕ} (hn : P.natDegree = n + 1)
    (S : Set ℂ) (s : ℂ → ℝ) {c t r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (ht : t ≤ c * r ^ (n + 1))
    (hframe : ∀ z ∈ S, c * ‖P.eval z‖ ≤ s z) :
    ∃ a : Fin (n + 1) → ℂ, {z : ℂ | z ∈ S ∧ s z ≤ t} ⊆
      ⋃ i, Metric.closedBall (a i) r := by
  obtain ⟨a, ha⟩ := fwMonicComplexFactors P hm hn
  refine ⟨a, fwPreparedSliceRootCover a S s hc hr ht ?_⟩
  intro z hz
  rw [← ha z]
  exact hframe z hz

end Q484.Local
