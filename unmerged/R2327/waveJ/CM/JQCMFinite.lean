import Mathlib
open Finset Filter
open scoped Topology
namespace Q484.JointCrystal

theorem cm_ultra_sum {I E : Type*} [NormedAddCommGroup E]
    (hu : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (s : Finset I) (f : I → E) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i ∈ s, ‖f i‖ ≤ ε) :
    ‖∑ i ∈ s, f i‖ ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hu _ _).trans (max_le (h a (by simp))
      (ih fun i hi => h i (by simp [hi])))

variable {F : Type*} [NormedField F]

def cm_triangle (a b : ℕ → F) (n : ℕ) : F :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i + j < n then a i * b j else 0

theorem cm_triangle_bound (hu : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a b : ℕ → F) (M δ : ℝ) (N : ℕ)
    (bound : ∀ i, ‖a i‖ ≤ M ∧ ‖b i‖ ≤ M)
    (tail : ∀ i ≥ N, ‖a i‖ ≤ δ ∧ ‖b i‖ ≤ δ)
    (n : ℕ) (hn : 2*N ≤ n) :
    ‖(∑ i ∈ range n, a i) * (∑ j ∈ range n, b j) - cm_triangle a b n‖ ≤ δ*M := by
  have hd := (norm_nonneg _).trans (tail N le_rfl).1
  have hm := (norm_nonneg _).trans (bound 0).1
  have he := mul_nonneg hd hm
  unfold cm_triangle
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine cm_ultra_sum hu _ _ he fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine cm_ultra_sum hu _ _ he fun j _ => ?_
  by_cases h : i + j < n
  · simpa only [if_pos h, sub_self, norm_zero] using he
  rw [if_neg h, sub_zero, norm_mul]
  by_cases hi : N ≤ i
  · exact mul_le_mul (tail i hi).1 (bound j).2 (norm_nonneg _) hd
  rw [mul_comm]
  exact mul_le_mul (tail j (by omega)).2 (bound i).1 (norm_nonneg _) hd

theorem cm_bounded_pair (a b : ℕ → F)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖a n‖ ≤ M ∧ ‖b n‖ ≤ M := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((ha.eventually (Metric.ball_mem_nhds 0 zero_lt_one)).and
      (hb.eventually (Metric.ball_mem_nhds 0 zero_lt_one)))
  refine ⟨1 + ∑ i ∈ range N, (‖a i‖ + ‖b i‖), by positivity, ?_⟩
  intro n
  by_cases hn : n < N
  · have h := Finset.single_le_sum (f := fun i => ‖a i‖ + ‖b i‖)
      (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (mem_range.mpr hn)
    constructor <;> linarith [norm_nonneg (a n), norm_nonneg (b n)]
  · have h := hN n (le_of_not_gt hn)
    simp only [Metric.mem_ball, dist_zero_right] at h
    have hs : 0 ≤ ∑ i ∈ range N, (‖a i‖ + ‖b i‖) := by positivity
    constructor <;> linarith [h.1,h.2]

end Q484.JointCrystal
