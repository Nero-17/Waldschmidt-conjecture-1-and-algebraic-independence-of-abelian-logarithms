import JMapSevenN6MeanMetricWindow
import JMapSevenN6MeanPolydisc

open MeasureTheory Filter Topology Metric Real
open scoped NNReal
namespace Q484.Projection
noncomputable section
set_option maxHeartbeats 2500000
variable {g : ℕ}
local notation "V" => (Fin g → ℂ)

private theorem n6MeanJoinRoot {κ m A X E J : ℝ} (hk : 0 < κ) (hm : 0 < m)
    (hj : 0 ≤ J) (g : ℕ)
    (h : A^2 * (π^g * (κ/m)^(2*g) * X^2) ≤ Real.exp (2*E) * J) :
    X * A ≤ Real.exp E * (m/κ)^g * π ^ (-((g : ℝ)/2)) * Real.sqrt J := by
  have hpi : 0 < π ^ g := pow_pos Real.pi_pos _
  have hr : 0 < κ / m := div_pos hk hm
  have sqbound : (X * A * (Real.sqrt (π^g) * (κ/m)^g))^2 ≤
      (Real.exp E * Real.sqrt J)^2 := by
    rw [mul_pow (Real.exp E),Real.sq_sqrt hj, sq (Real.exp E),← Real.exp_add,← two_mul]
    refine le_trans (le_of_eq ?_) h
    rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt hpi.le,← pow_mul,Nat.mul_comm g 2]
    ring
  have le := le_of_sq_le_sq sqbound (by positivity : 0 ≤ Real.exp E * Real.sqrt J)
  have inv : π ^ (-((g : ℝ)/2)) = (Real.sqrt (π^g))⁻¹ := by
    rw [Real.rpow_neg Real.pi_pos.le,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul Real.pi_pos.le]
    ring_nf
  rw [inv,← inv_div (κ : ℝ) m,inv_pow]
  exact ((le_div_iff₀ (by positivity : 0 < Real.sqrt (π^g) * (κ/m)^g)).mpr le).trans_eq
    (by rw [div_eq_mul_inv,mul_inv_rev]; ring)

/-- N6Mean local call site for the hm argument of Q484.PositiveSection.approximate.
N6Kodaira must supply the continuous representative F and its holomorphy
on the positive window. The chart comparison with the global L² bound V
and the identification of its unit-frame value with v remain inputs there. -/
theorem n6UniformMeanJoin (κ : ℝ) (hk : 0 < κ) (M : ℕ → ℕ) (η : ℕ → ℝ)
    (hm : ∀ n, 1 ≤ M n) (he : ∀ n, 0 < η n)
    (growth : Tendsto (fun n => (M n : ℝ) * η n) atTop atTop)
    (a r : V → ℝ) (L D : ℝ≥0)
    (ha : ∀ x, 0 < a x) (hl : LipschitzWith L (fun x => Real.log (a x)))
    (hr : LipschitzWith D r) :
    ∀ᶠ n in atTop, ∀ x : V, 4 * η n ≤ r x →
      let S := closedBall x (κ / M n)
      (∀ y ∈ S, 2 * η n < r y) ∧
      ∀ F : V → ℂ, Continuous F → (∀ y ∈ S, DifferentiableAt ℂ F y) →
        ‖F x‖ * a x ^ M n ≤ Real.exp (L * κ) * ((M n : ℝ)/κ)^g *
          π ^ (-((g : ℝ)/2)) * Real.sqrt (∫ y in S, a y ^ (2*M n) * ‖F y‖^2) := by
  filter_upwards [n6MeanMetricWindow κ hk M η hm he growth a r L D ha hl hr] with n window
  intro x hx S
  obtain ⟨_,inside,compare⟩ := window x hx
  refine ⟨fun y hy => (inside y hy).1,?_⟩
  intro F cont holo
  have pos : 0 < (M n : ℝ) := by exact_mod_cast (show 0 < M n from hm n)
  have mean := n6MeanPolydisc x (κ / M n) (div_pos hk pos) F holo
  have hJ : 0 ≤ ∫ y in S, a y ^ (2*M n) * ‖F y‖^2 :=
    integral_nonneg fun y => mul_nonneg (pow_pos (ha y) _).le (sq_nonneg _)
  apply n6MeanJoinRoot hk pos hJ g
  rw [← pow_mul, Nat.mul_comm (M n) 2]
  exact (mul_le_mul_of_nonneg_left mean (pow_pos (ha x) _).le).trans (compare F cont).1

/-- N6Mean global call site for the pointwise bound in halg of
Q484.PositiveSection.approximate. Algebraization must provide the actual
section, its continuous holomorphic representatives and their L² control
by U + V. This lemma only supplies the uniform point estimate. -/
theorem n6UniformMeanJoinGlobal (κ : ℝ) (hk : 0 < κ) (M : ℕ → ℕ)
    (hm : ∀ n, 1 ≤ M n) (growth : Tendsto (fun n => (M n : ℝ)) atTop atTop)
    (a : V → ℝ) (L : ℝ≥0) (ha : ∀ x, 0 < a x)
    (hl : LipschitzWith L (fun x => Real.log (a x))) :
    ∀ᶠ n in atTop, ∀ x : V, ∀ F : V → ℂ, Continuous F →
      (∀ y ∈ closedBall x (κ / M n), DifferentiableAt ℂ F y) →
      ‖F x‖ * a x ^ M n ≤ Real.exp (L * κ) * ((M n : ℝ)/κ)^g *
        π ^ (-((g : ℝ)/2)) * Real.sqrt
          (∫ y in closedBall x (κ / M n), a y ^ (2*M n) * ‖F y‖^2) := by
  have grow : Tendsto (fun n => (M n : ℝ) * 1) atTop atTop := by simpa using growth
  have win := n6UniformMeanJoin κ hk M (fun _ => 1) hm (fun _ => by norm_num) grow
    a (fun _ => 4) L 0 ha hl (LipschitzWith.const 4)
  exact win.mono fun n h x => (h x (by norm_num)).2

#print axioms n6UniformMeanJoin
#print axioms n6UniformMeanJoinGlobal
end
end Q484.Projection
