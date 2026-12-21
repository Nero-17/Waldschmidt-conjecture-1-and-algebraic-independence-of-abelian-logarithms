import JActualMilneNetwork
namespace Q484.Spectral
open Real

theorem milneMeshCost {I : Type} [Fintype I] {S : Finset (ℝ × ℝ)}
    (site : I → ↥S) (D : I → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) (hv : V ≠ 0) {δ C M : ℝ} {N : ℕ}
    (hδ : 0 ≤ δ) (pos : ∀ i, 0 < Fintype.card (D i))
    (bits : (∑ i, log (Fintype.card (D i)) / log 2) ≤ C * N)
    (moving : ∀ T ∈ n6CompleteTargets, ∀ q : ↥S → T.Y,
      (∀ a b, T.dist (q a) (q b) ≤ cartesianLength a.val b.val) →
      ∃ x : I → T.Y, (∀ i, T.dist (x i) (q (site i)) ≤ δ) ∧ T.cost I x D V ≤ M) :
    ∀ T ∈ n6CompleteTargets, ∀ q : ↥S → T.Y,
      (∀ a b, T.dist (q a) (q b) ≤ cartesianLength a.val b.val) →
      T.cost I (q ∘ site) D V ≤ M + δ * (C * N) := by
  intro T ht q hq
  obtain ⟨x,hd,hcost⟩ := moving T ht q hq
  have ordinary : T.ordinary := ht.1
  refine (ordinary.transport I x (q ∘ site) D V hv).trans (add_le_add hcost ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bits hδ)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp : (1 : ℝ) ≤ (Fintype.card (D i) : ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card (D i) from pos i)
  exact mul_le_mul_of_nonneg_right (hd i)
    (div_nonneg (Real.log_nonneg hp) (Real.log_nonneg (by norm_num)))

end Q484.Spectral
