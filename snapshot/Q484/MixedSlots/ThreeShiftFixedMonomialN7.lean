import Q484.MixedSlots.ThreeShiftFixedRowsN7

namespace Q484.MixedSlots

theorem threeShiftFixedMonomialN7 {M L : Type} [NormedField M] [IsUltrametricDist M]
    {N : ℕ} {x y : L → M}
    (rows : ∀ l, ‖(N : M)^2 * x l‖ ≤ 1 ∧ ‖(N : M)^3 * y l‖ ≤ 1)
    (D : ℕ) (s : Finset L) (a b : L → ℕ)
    (degree : (∑ l ∈ s, (2 * a l + 3 * b l)) ≤ D) :
    ‖(N : M)^D * ∏ l ∈ s, (x l ^ a l * y l ^ b l)‖ ≤ 1 := by
  have small : ∀ n : ℕ, ‖(n : M)‖ ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  have factor :
      (N : M)^D * ∏ l ∈ s, (x l ^ a l * y l ^ b l) =
        (N : M)^(D - ∑ l ∈ s, (2 * a l + 3 * b l)) *
          ∏ l ∈ s, (((N : M)^2 * x l)^a l * ((N : M)^3 * y l)^b l) := by
    conv_lhs => lhs; rw [← Nat.sub_add_cancel degree, pow_add]
    rw [mul_assoc, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro l _
    rw [pow_add, pow_mul, pow_mul, mul_pow, mul_pow]
    ac_rfl
  rw [factor, norm_mul, norm_pow, norm_prod]
  refine mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (small N)) (by positivity) ?_
  have product : ∀ (f : L → ℝ), (∀ l, 0 ≤ f l) → (∀ l, f l ≤ 1) →
      ∀ t : Finset L, (∏ l ∈ t, f l) ≤ 1 := by
    classical
    intro f hn hu t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert l t hl ih =>
      rw [Finset.prod_insert hl]
      exact mul_le_one₀ (hu l) (Finset.prod_nonneg (fun i _ => hn i)) ih
  refine product _ (fun _ => norm_nonneg _) ?_ s
  intro l
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (rows l).1) (by positivity)
    (pow_le_one₀ (norm_nonneg _) (rows l).2)

#print axioms threeShiftFixedMonomialN7

theorem threeShiftFixedPolynomialN7 {M L I : Type} [NormedField M] [IsUltrametricDist M]
    {N : ℕ} {x y : L → M}
    (rows : ∀ l, ‖(N : M)^2 * x l‖ ≤ 1 ∧ ‖(N : M)^3 * y l‖ ≤ 1)
    (D : ℕ) (s : Finset L) (terms : Finset I) (a b : I → L → ℕ) (c : I → M)
    (hc : ∀ i ∈ terms, ‖c i‖ ≤ 1)
    (degree : ∀ i ∈ terms, (∑ l ∈ s, (2 * a i l + 3 * b i l)) ≤ D) :
    ‖(N : M)^D * ∑ i ∈ terms, c i * ∏ l ∈ s, (x l ^ a i l * y l ^ b i l)‖ ≤ 1 := by
  classical
  rw [Finset.mul_sum]
  induction terms using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [mul_left_comm, norm_mul]
      exact mul_le_one₀ (hc i (Finset.mem_insert_self _ _)) (norm_nonneg _)
        (threeShiftFixedMonomialN7 rows D s (a i) (b i) (degree i (Finset.mem_insert_self _ _)))
    · exact ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
        (fun j hj => degree j (Finset.mem_insert_of_mem hj))

#print axioms threeShiftFixedPolynomialN7
end Q484.MixedSlots
