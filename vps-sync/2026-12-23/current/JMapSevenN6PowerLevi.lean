import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

namespace Q484.Projection
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def n6FramePotential (a : V → ℝ) (x : V) : ℝ := -Real.log (a x ^ 2)

def n6FrameLevi (a : V → ℝ) (x v : V) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ (n6FramePotential a)) x
  (H v v + H (Complex.I • v) (Complex.I • v)) / 4

theorem n6FrameLevi_pow (a : V → ℝ) (M : ℕ) (x v : V) :
    n6FrameLevi (fun y => a y ^ M) x v = (M : ℝ) * n6FrameLevi a x v := by
  have hp : n6FramePotential (fun y => a y ^ M) = (M : ℝ) • n6FramePotential a := by
    funext y
    change -Real.log ((a y ^ M) ^ 2) = (M : ℝ) * (-Real.log (a y ^ 2))
    rw [← pow_mul, Nat.mul_comm M 2, pow_mul, Real.log_pow, mul_neg]
  unfold n6FrameLevi
  have hess : fderiv ℝ (fderiv ℝ (n6FramePotential (fun y => a y ^ M))) =
      (M : ℝ) • fderiv ℝ (fderiv ℝ (n6FramePotential a)) := by
    rw [hp, fderiv_const_smul_field]
    exact fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ (n6FramePotential a)) (M : ℝ)
  rw [hess]
  let H := fderiv ℝ (fderiv ℝ (n6FramePotential a)) x
  change ((M : ℝ) * H v v + (M : ℝ) * H (Complex.I • v) (Complex.I • v)) / 4 =
    (M : ℝ) * ((H v v + H (Complex.I • v) (Complex.I • v)) / 4)
  ring

/-- Local curvature of the tensor power in the same frame and flat metric. -/
theorem n6PowerLevi (a : V → ℝ) (x : V) (ha : 0 < a x)
    (hs : ContDiffAt ℝ 2 a x) (c : ℝ) (hc : 0 < c)
    (base : ∀ v : V, c * ‖v‖ ^ 2 ≤ n6FrameLevi a x v) (M : ℕ) :
    ContDiffAt ℝ 2 (n6FramePotential (fun y => a y ^ M)) x ∧
    (0 < M → 0 < c * (M : ℝ)) ∧
    ∀ v : V, n6FrameLevi (fun y => a y ^ M) x v = (M : ℝ) * n6FrameLevi a x v ∧
      (c * (M : ℝ)) * ‖v‖ ^ 2 ≤ n6FrameLevi (fun y => a y ^ M) x v := by
  refine ⟨?_, fun hM => mul_pos hc (Nat.cast_pos.mpr hM), ?_⟩
  · exact (((hs.pow M).pow 2).log (pow_ne_zero 2 (pow_ne_zero M ha.ne'))).neg
  intro v
  refine ⟨n6FrameLevi_pow a M x v, ?_⟩
  rw [n6FrameLevi_pow, mul_comm c (M : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (base v) (Nat.cast_nonneg M)

#print axioms n6FrameLevi_pow
#print axioms n6PowerLevi
end
end Q484.Projection
