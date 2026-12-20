import Q484.HeightFull.JetShiftCompose
import Q484.Height.Sampling

namespace Q484.HeightDisk
open Q484.Height NormedSpace
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]

theorem chosenPointShift (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x : ℕ → K} {u v : K} {d : ℕ} (a : ℕ)
    (hx : ∀ n, ‖x n‖ ≤ ((p:ℝ)^3)^(n+d))
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) :
    HasSum (fun j : ℕ => jetShift x u (a+j) / (j.factorial : K) * v^j)
      (jetShift x (u+v) a) := by
  rw [← jetShift_comp p hx hu hv]
  exact (jetShift_estimate p (d := d) (fun n => (jetShift_estimate p hx hu n).2) hv a).1.of_norm.hasSum

theorem chosenPointShiftB (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {b : ℕ → K} {u v : K} {d : ℕ} (a : ℕ) (s t : K)
    (hb : ∀ n, ‖b n‖ ≤ ((p:ℝ)^3)^(n+d))
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹) :
    HasSum (fun j : ℕ => jetShiftB b u s (a+j) / (j.factorial : K) * v^j +
      if j = 0 ∧ a = 0 then t else 0) (jetShiftB b (u+v) (s+t) a) := by
  have e (w : K) : HasSum (fun j : ℕ => if j = 0 ∧ a = 0 then w else 0)
      (if a = 0 then w else 0) := by
    convert hasSum_single (f := fun j : ℕ => if j = 0 ∧ a = 0 then w else 0) 0
      (fun j hj => by simp [hj]) using 1
    simp
  have h := ((chosenPointShift p a hb hu hv).add (e s)).add (e t)
  rw [jetShiftB]
  convert h using 1
  · funext j
    by_cases hj : j = 0
    · subst j
      simp [jetShiftB]
    · simp [jetShiftB,hj]
  · split <;> simp [add_assoc]

theorem chosenTorusShift {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] (ρ u v : K)
    (hu : u ∈ Metric.eball (0 : K) (expSeries K K).radius)
    (hv : v ∈ Metric.eball (0 : K) (expSeries K K).radius) :
    HasSum (fun j : ℕ => ρ * exp u * (v^j / (j.factorial : K))) (ρ * exp (u+v)) := by
  rw [exp_add_of_mem_ball hu hv, ← mul_assoc]
  exact (expSeries_div_hasSum_exp_of_mem_ball K v hv).mul_left _

omit [IsUltrametricDist K] [CharZero K] in
theorem chosenInverseShift (X P : K) (hp : P ≠ 0) (hx : ‖P⁻¹ * X‖ < 1) :
    HasSum (fun j : ℕ => -(P⁻¹)^(j+1) * X^j) (X-P)⁻¹ := by
  have h := (hasSum_geometric_of_norm_lt_one hx).mul_left (-P⁻¹)
  convert h using 1
  · funext j
    rw [mul_pow,pow_succ]
    ring
  · rw [← inv_neg, ← mul_inv]
    congr 1
    field_simp
    ring

#print axioms chosenPointShift
#print axioms chosenPointShiftB
#print axioms chosenTorusShift
#print axioms chosenInverseShift
end Q484.HeightDisk
