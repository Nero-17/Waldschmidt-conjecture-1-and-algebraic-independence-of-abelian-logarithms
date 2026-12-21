import Q484.TraceFull.OnePlace
namespace Q484.TraceFull
variable {K F : Type} [NormedField K] [Field F]

theorem pack1431_ultra {t : ℕ}
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (x y : Fin t → K) (ε : ℝ) (hε : 0 ≤ ε)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    (hxy : ∀ i, ‖x i - y i‖ ≤ ε) :
    ‖(∏ i, x i) - ∏ i, y i‖ ≤ ε := by
  classical
  have h : ∀ s : Finset (Fin t), ‖∏ i ∈ s, y i‖ ≤ 1 ∧
      ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ ε := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hε
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      constructor
      · rw [norm_mul]
        exact (mul_le_mul (hy i) ih.1 (norm_nonneg _) zero_le_one).trans (by simp)
      · rw [show x i * (∏ j ∈ s, x j) - y i * (∏ j ∈ s, y j) =
            x i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) +
            (x i - y i) * (∏ j ∈ s, y j) by ring]
        apply (ultra _ _).trans
        apply max_le
        · rw [norm_mul]
          exact (mul_le_mul (hx i) ih.2 (norm_nonneg _) zero_le_one).trans (by simp)
        · rw [norm_mul]
          exact (mul_le_mul (hxy i) ih.1 (norm_nonneg _) hε).trans (by simp)
  exact (h Finset.univ).2

theorem pack1431_one_sample_fit {U V L : Type} [Fintype L] [DecidableEq L] (i : L)
    (embed : F →+* K) (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (original : Matrix U V F) (sample : L → Matrix U V F)
    (P : ℝ) (t : ℕ) (hx : ∀ r s, ‖embed (original r s)‖ ≤ 1)
    (hy : ∀ r s, ‖embed (sample i r s)‖ ≤ 1)
    (hxy : ∀ r s, ‖embed (original r s - sample i r s)‖ ≤ (2 : ℝ) ^ (-P))
    (j : (Fin t → U) × (Fin t → V)) :
    ‖(∏ k, embed (original (j.1 k) (j.2 k))) -
      ∑ l, (if l = i then (1 : K) else 0) *
        ∏ k, embed (sample l (j.1 k) (j.2 k))‖ ≤ (2 : ℝ) ^ (-P) := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact pack1431_ultra ultra _ _ _ (by positivity)
    (fun k => hx (j.1 k) (j.2 k)) (fun k => hy (j.1 k) (j.2 k))
    (fun k => by simpa only [map_sub] using hxy (j.1 k) (j.2 k))
end Q484.TraceFull
