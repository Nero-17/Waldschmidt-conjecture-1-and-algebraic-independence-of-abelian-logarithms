import JMapSevenN6PowerLevi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Field

namespace Q484.Projection
noncomputable section
open scoped ComplexConjugate
set_option maxHeartbeats 1600000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type*} [Fintype ι]

/-- The first argument is conjugate linear. Both components use the real Hessian. -/
def n6BKLeviH (D : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : ℂ :=
  (((D v w + D (Complex.I • v) (Complex.I • w)) / 4 : ℝ) : ℂ) +
    Complex.I * (((D (Complex.I • v) w - D v (Complex.I • w)) / 4 : ℝ) : ℂ)

private theorem n6SplitScalar (z : ℂ) (v : V) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) z.re,
      RCLike.real_smul_eq_coe_smul (K := ℂ) z.im]
  change z • v = (z.re : ℂ) • v + (z.im : ℂ) • (Complex.I • v)
  rw [← mul_smul, ← add_smul, Complex.re_add_im]

private theorem n6SplitIScalar (z : ℂ) (v : V) :
    Complex.I • (z • v) = (-z.im) • v + z.re • (Complex.I • v) := by
  rw [← mul_smul, n6SplitScalar, Complex.mul_re, Complex.mul_im]
  simp

private theorem n6BKEntry (D : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) (z u : ℂ) :
    (n6BKLeviH D v w * u * conj z).re =
      (D (z • v) (u • w) +
        D (Complex.I • (z • v)) (Complex.I • (u • w))) / 4 := by
  rw [n6SplitIScalar z v, n6SplitIScalar u w, n6SplitScalar z v, n6SplitScalar u w]
  simp only [n6BKLeviH, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
    Complex.conj_im, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem n6BKSum (D : V →L[ℝ] V →L[ℝ] ℝ) (w : ι → V) :
    (∑ i, ∑ j, D (w j) (w i)) = D (∑ i, w i) (∑ i, w i) := by
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [map_sum D, sum_apply]
  simp only [map_sum]

theorem n6BKLeviIdentity (a : V → ℝ) (x : V) (v : ι → V) (y : ι → ℂ) :
    let D := fderiv ℝ (fderiv ℝ (n6FramePotential a)) x
    (∑ i, ∑ j, n6BKLeviH D (v j) (v i) * y i * conj (y j)).re =
      n6FrameLevi a x (∑ i, y i • v i) := by
  intro D
  simp only [Complex.re_sum, n6BKEntry, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [n6BKSum D (fun i => y i • v i), n6BKSum D (fun i => Complex.I • (y i • v i))]
  unfold n6FrameLevi
  simp only [Finset.smul_sum, D]

theorem n6BKLeviContraction (a : V → ℝ) (x : V) (ha : 0 < a x)
    (hs : ContDiffAt ℝ 2 a x) (c : ℝ) (hc : 0 < c)
    (base : ∀ w : V, c * ‖w‖ ^ 2 ≤ n6FrameLevi a x w) (M : ℕ)
    (v : OrthonormalBasis ι ℂ V) (y : ι → ℂ) :
    let D := fderiv ℝ (fderiv ℝ (n6FramePotential (fun t => a t ^ M))) x
    let Q := (∑ i, ∑ j, n6BKLeviH D (v j) (v i) * y i * conj (y j)).re
    Q = n6FrameLevi (fun t => a t ^ M) x (∑ i, y i • v i) ∧
    (c * (M : ℝ)) * (∑ i, ‖y i‖ ^ 2) ≤ Q := by
  intro D Q
  have eq : Q = n6FrameLevi (fun t => a t ^ M) x (∑ i, y i • v i) :=
    n6BKLeviIdentity (fun t => a t ^ M) x v y
  refine ⟨eq, ?_⟩
  have norm : ‖∑ i, y i • v i‖ ^ 2 = ∑ i, ‖y i‖ ^ 2 := by
    let z : EuclideanSpace ℂ ι := WithLp.toLp 2 y
    change ‖∑ i, z i • v i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2
    rw [v.sum_repr_symm, v.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
  rw [eq, ← norm]
  exact ((n6PowerLevi a x ha hs c hc base M).2.2 _).2

#print axioms n6BKLeviIdentity
#print axioms n6BKLeviContraction
end
end Q484.Projection
