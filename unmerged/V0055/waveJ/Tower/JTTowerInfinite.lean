import JSTowerInfinite

namespace Q484.Mixed
open NumberField
open scoped NumberField Classical

/-- A single nonnegative loss per row controls all jets at that place. -/
theorem towerInfiniteLossRows {F I S : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] {d J bound : ℕ}
    (a : S → I → (Fin d → ℕ) → F)
    (loss : InfinitePlace F → I → ℝ)
    (cut base slope aa : InfinitePlace F → ℝ)
    (hn : ∀ l i, 0 ≤ loss l i) (hc : ∀ l, 0 < cut l)
    (mass : ∀ l, ∑ i, loss l i ≤ (bound : ℝ) * cut l)
    (hs : ∀ l, 0 ≤ slope l)
    (hb : ∀ l, base l + cut l + (J : ℝ) * slope l ≤ Real.log 2 * aa l)
    (jets : ∀ (l : InfinitePlace F) u i k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ Real.exp
        (base l + loss l i + ((∑ j, k j : ℕ) : ℝ) * slope l)) :
    ∃ bad' : InfinitePlace F → Finset I, (∀ l, (bad' l).card ≤ bound) ∧
      ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
        ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l := by
  let bad' : InfinitePlace F → Finset I :=
    fun l => Finset.univ.filter (fun i => cut l ≤ loss l i)
  refine ⟨bad', ?_, towerInfiniteJetBudget a bad' (fun l => base l + cut l)
    slope aa hs hb ?_⟩
  · intro l
    have h : ((bad' l).card : ℝ) * cut l ≤ (bound : ℝ) * cut l := by
      calc
        _ = ∑ _i ∈ bad' l, cut l := by simp
        _ ≤ ∑ i ∈ bad' l, loss l i := Finset.sum_le_sum fun i hi =>
          (Finset.mem_filter.mp hi).2
        _ ≤ ∑ i, loss l i := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun i _ _ => hn l i)
        _ ≤ _ := mass l
    exact_mod_cast (le_of_mul_le_mul_right h (hc l))
  · intro l u i hi k hk
    have h : loss l i ≤ cut l := le_of_not_ge fun hge =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    refine (jets l u i k hk).trans (Real.exp_le_exp.mpr ?_)
    dsimp only
    linarith only [h]

end Q484.Mixed
