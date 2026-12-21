import Q484.TraceFull.OnePlace
namespace Q484.TraceFull

theorem path1431_finite {β F K : Type} [Field F] [NormedField K]
    (σ : F →+* K) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (length : β → ℕ) (x : (p : β) → Fin (length p) → F)
    (paths : Finset β) (L : ℕ) (h : ℝ) (hh : 0 ≤ h)
    (hlen : ∀ p ∈ paths, length p ≤ L)
    (hx : ∀ p ∈ paths, ∀ k, ‖σ (x p k)‖ ≤ (2 : ℝ) ^ h) :
    ‖σ (∑ p ∈ paths, ∏ k, x p k)‖ ≤ ((2 : ℝ) ^ h) ^ L := by
  classical
  have hbase : 1 ≤ (2 : ℝ) ^ h := Real.one_le_rpow (by norm_num) hh
  have hprod : ∀ p ∈ paths, ‖σ (∏ k, x p k)‖ ≤ ((2 : ℝ) ^ h) ^ L := by
    intro p hp
    rw [map_prod, norm_prod]
    calc
      _ ≤ ∏ _k : Fin (length p), (2 : ℝ) ^ h :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => hx p hp k)
      _ = ((2 : ℝ) ^ h) ^ length p := by simp
      _ ≤ _ := pow_le_pow_right₀ hbase (hlen p hp)
  rw [map_sum]
  have hsum : ∀ s : Finset β, s ⊆ paths →
      ‖∑ p ∈ s, σ (∏ k, x p k)‖ ≤ ((2 : ℝ) ^ h) ^ L := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, norm_zero]
      exact pow_nonneg (zero_le_one.trans hbase) _
    | @insert p s hp ih =>
      intro hs
      rw [Finset.sum_insert hp]
      exact (ultra _ _).trans (max_le (hprod p (hs (Finset.mem_insert_self p s)))
        (ih (fun _ hi => hs (Finset.mem_insert_of_mem hi))))
  exact hsum paths (fun _ hmem => hmem)
end Q484.TraceFull
