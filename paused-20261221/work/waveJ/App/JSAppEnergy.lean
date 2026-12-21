import JMAppSample
namespace Q484.JAppHetero

/-- Appendix B 5164–5185. Keep one common set of sample coordinates. -/
theorem chain_sum_sq_add_le {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : ∑ i, x i ^ 2 ≤ A ^ 2)
    (hy : ∑ i, y i ^ 2 ≤ B ^ 2) :
    ∑ i, (x i + y i) ^ 2 ≤ (A + B) ^ 2 := by
  apply le_of_mul_le_mul_left _ (mul_pos hA hB)
  calc
    A * B * ∑ i, (x i + y i) ^ 2
        ≤ ∑ i, (A + B) * (B * x i ^ 2 + A * y i ^ 2) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro i _
          nlinarith only [sq_nonneg (x i * B - y i * A)]
    _ = (A + B) * (B * (∑ i, x i ^ 2) + A * (∑ i, y i ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (A + B) * (B * A ^ 2 + A * B ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hx hB.le)
              (mul_le_mul_of_nonneg_left hy hA.le))
            (add_pos hA hB).le
    _ = A * B * (A + B) ^ 2 := by ring

theorem chain_sum_sq_finset_le {I J : Type*} [Fintype J]
    (s : Finset I) (x : I → J → ℝ) (A : I → ℝ)
    (hA : ∀ i ∈ s, 0 < A i)
    (hx : ∀ i ∈ s, ∑ j, (x i j) ^ 2 ≤ (A i) ^ 2) :
    ∑ j, (∑ i ∈ s, x i j) ^ 2 ≤ (∑ i ∈ s, A i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hAi := hA i (Finset.mem_insert_self i s)
    have hxi := hx i (Finset.mem_insert_self i s)
    have hAs : ∀ k ∈ s, 0 < A k := fun k hk =>
      hA k (Finset.mem_insert_of_mem hk)
    have hxs : ∀ k ∈ s, ∑ j, (x k j) ^ 2 ≤ (A k) ^ 2 :=
      fun k hk => hx k (Finset.mem_insert_of_mem hk)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hxi
    have hsum : 0 < ∑ k ∈ s, A k := Finset.sum_pos hAs hs
    simp only [Finset.sum_insert hi]
    exact chain_sum_sq_add_le (x i) (fun j => ∑ k ∈ s, x k j)
      (A i) (∑ k ∈ s, A k) hAi hsum hxi (ih hAs hxs)

theorem joint_tail_sample25 {I J P S : Type} [Fintype P] [Fintype S]
    [Nonempty P] [Nonempty S] [Fintype J] (s : Finset I)
    (x : I → P × S × J → ℝ) (A : I → ℝ)
    (hA : ∀ i ∈ s, 0 < A i)
    (hx : ∀ i ∈ s, ∑ j, (x i j) ^ 2 ≤ (A i) ^ 2) :
    ∃ p : P, ∃ u : S, (∑ j : J, (∑ i ∈ s, x i (p,u,j)) ^ 2) ≤
      (∑ i ∈ s, A i) ^ 2 / ((Fintype.card P : ℝ) * Fintype.card S) := by
  apply select_joint_sample (fun p u => ∑ j : J, (∑ i ∈ s, x i (p,u,j)) ^ 2)
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [Fintype.sum_prod_type] using chain_sum_sq_finset_le s x A hA hx
end Q484.JAppHetero
