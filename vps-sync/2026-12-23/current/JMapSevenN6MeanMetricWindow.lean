import Mathlib

open MeasureTheory Filter Topology Metric
open scoped NNReal
namespace Q484.Projection
noncomputable section
set_option maxHeartbeats 2000000

variable {g : ℕ}

private theorem n6WindowRatio {a : (Fin g → ℂ) → ℝ} {L : ℝ≥0}
    (ha : ∀ x, 0 < a x) (hl : LipschitzWith L (fun x => Real.log (a x)))
    {M : ℕ} (hm : 0 < M) {κ : ℝ} {x y : Fin g → ℂ} (hxy : dist x y ≤ κ / M) :
    a x ^ M / a y ^ M ≤ Real.exp (L * κ) := by
  have hp : 0 < (M : ℝ) := by exact_mod_cast hm
  have hd : Real.log (a x) - Real.log (a y) ≤ (L : ℝ) * (κ / M) := by
    have h := hl.dist_le_mul_of_le hxy
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  have hx := pow_pos (ha x) M
  have hy := pow_pos (ha y) M
  apply (Real.log_le_log_iff (div_pos hx hy) (Real.exp_pos _)).mp
  rw [Real.log_div hx.ne' hy.ne', Real.log_pow, Real.log_pow, Real.log_exp, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left hd hp.le).trans_eq ?_
  field_simp <;> ring

private theorem n6WindowIntegral {S : Set (Fin g → ℂ)} (hS : IsCompact S)
    (w v : (Fin g → ℂ) → ℝ) (hw : Continuous w) (hv : Continuous v)
    (c : ℝ) (h : ∀ y ∈ S, w y ≤ c * v y) (F : (Fin g → ℂ) → ℂ) (hf : Continuous F) :
    (∫ y in S, w y * ‖F y‖ ^ 2) ≤ c * ∫ y in S, v y * ‖F y‖ ^ 2 := by
  rw [← integral_const_mul]
  have cc : Continuous (fun _ : Fin g → ℂ => c) := continuous_const
  apply setIntegral_mono_on
    ((hw.mul (hf.norm.pow 2)).continuousOn.integrableOn_compact hS)
    ((cc.mul (hv.mul (hf.norm.pow 2))).continuousOn.integrableOn_compact hS)
    hS.measurableSet
  intro y hy
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y hy) (sq_nonneg _)

private theorem n6WindowSquare {x y E : ℝ} (hx : 0 < x) (hy : 0 < y)
    (M : ℕ) (h : x ^ M / y ^ M ≤ Real.exp E) :
    x ^ (2*M) ≤ Real.exp (2*E) * y ^ (2*M) := by
  have le := (div_le_iff₀ (pow_pos hy M)).mp h
  rw [Nat.mul_comm 2 M, pow_mul, pow_mul, two_mul, Real.exp_add, ← sq, ← mul_pow]
  exact pow_le_pow_left₀ (pow_pos hx M).le le 2

/-- The threshold is uniform in the centre and in the continuous representative.
The sup metric on the product gives the closed polydisc and volume is product volume. -/
theorem n6MeanMetricWindow (κ : ℝ) (hk : 0 < κ) (M : ℕ → ℕ) (η : ℕ → ℝ)
    (hm : ∀ n, 1 ≤ M n) (he : ∀ n, 0 < η n)
    (growth : Tendsto (fun n => (M n : ℝ) * η n) atTop atTop)
    (a r : (Fin g → ℂ) → ℝ) (L D : ℝ≥0)
    (ha : ∀ x, 0 < a x) (hl : LipschitzWith L (fun x => Real.log (a x)))
    (hr : LipschitzWith D r) :
    ∀ᶠ n in atTop, ∀ x : Fin g → ℂ, 4 * η n ≤ r x →
      let S := closedBall x (κ / M n)
      S = Set.pi Set.univ (fun j => closedBall (x j) (κ / M n)) ∧
      (∀ y ∈ S, 2 * η n < r y ∧
        a x ^ M n / a y ^ M n ≤ Real.exp (L * κ) ∧
        a y ^ M n / a x ^ M n ≤ Real.exp (L * κ)) ∧
      ∀ F : (Fin g → ℂ) → ℂ, Continuous F →
        a x ^ (2*M n) * (∫ y in S, ‖F y‖ ^ 2) ≤
          Real.exp (2 * ((L : ℝ) * κ)) * (∫ y in S, a y ^ (2*M n) * ‖F y‖ ^ 2) ∧
        (∫ y in S, a y ^ (2*M n) * ‖F y‖ ^ 2) ≤
          Real.exp (2 * ((L : ℝ) * κ)) * (a x ^ (2*M n) * ∫ y in S, ‖F y‖ ^ 2) := by
  have ca : Continuous a := by
    have eq : a = fun x => Real.exp (Real.log (a x)) := funext fun x => (Real.exp_log (ha x)).symm
    rw [eq]
    exact hl.continuous.rexp
  filter_upwards [growth.eventually (eventually_gt_atTop ((D : ℝ) * κ))] with n hn
  intro x hx S
  have pos : 0 < (M n : ℝ) := by exact_mod_cast (show 0 < M n from hm n)
  have small : (D : ℝ) * (κ / M n) < η n := by
    rw [← mul_div_assoc, div_lt_iff₀ pos, mul_comm (η n)]
    exact hn
  have point (y) (hy : y ∈ S) : 2 * η n < r y ∧
      a x ^ M n / a y ^ M n ≤ Real.exp (L * κ) ∧
      a y ^ M n / a x ^ M n ≤ Real.exp (L * κ) := by
    have dy : dist y x ≤ κ / M n := hy
    have dx : dist x y ≤ κ / M n := (dist_comm _ _).trans_le dy
    have d := hr.dist_le_mul_of_le dx
    rw [Real.dist_eq] at d
    refine ⟨?_,n6WindowRatio ha hl (hm n) dx,n6WindowRatio ha hl (hm n) dy⟩
    linarith [(le_abs_self (r x - r y)).trans d,he n]
  refine ⟨closedBall_pi x (div_pos hk pos).le,point,?_⟩
  intro F hf
  have compact : IsCompact S := isCompact_closedBall _ _
  constructor
  · rw [← integral_const_mul]
    exact n6WindowIntegral compact (fun _ => a x ^ (2*M n)) (fun y => a y ^ (2*M n))
      continuous_const (ca.pow _) _ (fun y hy =>
        n6WindowSquare (ha x) (ha y) (M n) (point y hy).2.1) F hf
  · rw [← integral_const_mul (a x ^ (2*M n))]
    exact n6WindowIntegral compact (fun y => a y ^ (2*M n)) (fun _ => a x ^ (2*M n))
      (ca.pow _) continuous_const _ (fun y hy =>
        n6WindowSquare (ha y) (ha x) (M n) (point y hy).2.2) F hf

#print axioms n6MeanMetricWindow
end
end Q484.Projection
