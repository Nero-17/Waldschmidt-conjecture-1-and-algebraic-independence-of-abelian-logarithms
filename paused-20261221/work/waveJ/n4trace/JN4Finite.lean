import Mathlib

namespace Q484.N4

variable {K I J : Type*} [NormedField K]

theorem finite_sum_bound (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset I) (f : I → K) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem finite_test_bound (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset I) (samples : Finset J) (a x : I → K) (y : J → I → K)
    (c : J → K) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ B)
    (he : ∀ i ∈ s, ‖x i - ∑ j ∈ samples, c j * y j i‖ ≤ r) :
    ‖(∑ i ∈ s, a i * x i) -
      ∑ j ∈ samples, c j * ∑ i ∈ s, a i * y j i‖ ≤ B * r := by
  have h : (∑ j ∈ samples, c j * ∑ i ∈ s, a i * y j i) =
      ∑ i ∈ s, a i * ∑ j ∈ samples, c j * y j i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [h, ← Finset.sum_sub_distrib]
  apply finite_sum_bound hu _ _ (mul_nonneg hB hr)
  intro i hi
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (ha i hi) (he i hi) (norm_nonneg _) hB

theorem finite_tensor_vanishing (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {t : ℕ} (s : Finset (Fin t → I)) (samples : Finset J)
    (a : (Fin t → I) → K) (x : I → K) (y : J → I → K) (c : J → K)
    {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (ha : ∀ i ∈ s, ‖a i‖ ≤ B)
    (he : ∀ i ∈ s, ‖(∏ k, x (i k)) -
      ∑ j ∈ samples, c j * ∏ k, y j (i k)‖ ≤ r)
    (hz : ∀ j ∈ samples, (∑ i ∈ s, a i * ∏ k, y j (i k)) = 0) :
    ‖∑ i ∈ s, a i * ∏ k, x (i k)‖ ≤ B * r := by
  have h := finite_test_bound hu s samples a (fun i => ∏ k, x (i k))
    (fun j i => ∏ k, y j (i k)) c hB hr ha he
  have hzero : (∑ j ∈ samples, c j * ∑ i ∈ s, a i * ∏ k, y j (i k)) = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
  rw [hzero, sub_zero] at h
  exact h

end Q484.N4
