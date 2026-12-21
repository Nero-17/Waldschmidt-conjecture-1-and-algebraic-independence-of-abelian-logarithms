import Mathlib

namespace Q484.N4Trace

theorem tensor_error {ι K : Type*} [NormedField K] (s : Finset ι) (x y : ι → K)
    {B δ : ℝ} (hb : 1 ≤ B) (hd : 0 ≤ δ)
    (hx : ∀ i ∈ s, ‖x i‖ ≤ B) (hy : ∀ i ∈ s, ‖y i‖ ≤ B)
    (he : ∀ i ∈ s, ‖x i - y i‖ ≤ δ) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤ (s.card : ℝ) * δ * B ^ s.card := by
  classical
  have hb0 : 0 ≤ B := le_trans zero_le_one hb
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hp : ‖∏ j ∈ s, y j‖ ≤ B ^ s.card := by
      rw [norm_prod]
      have bound (t : Finset ι) (ht : t ⊆ s) : (∏ j ∈ t, ‖y j‖) ≤ B ^ t.card := by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hj ih' =>
          rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
          exact mul_le_mul (hy j (Finset.mem_insert_of_mem (ht (by simp))))
            (ih' (fun k hk => ht (Finset.mem_insert_of_mem hk))) (by positivity) hb0
      exact bound s (by exact fun _ h => h)
    have h := ih (fun j hj => hx j (Finset.mem_insert_of_mem hj))
      (fun j hj => hy j (Finset.mem_insert_of_mem hj))
      (fun j hj => he j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    rw [show x i * (∏ j ∈ s, x j) - y i * (∏ j ∈ s, y j) =
        x i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) + (x i - y i) * (∏ j ∈ s, y j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hx i (by simp)) h (norm_nonneg _) hb0)
      (mul_le_mul (he i (by simp)) hp (norm_nonneg _) hd)).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ δ * B ^ s.card by positivity)]

end Q484.N4Trace
