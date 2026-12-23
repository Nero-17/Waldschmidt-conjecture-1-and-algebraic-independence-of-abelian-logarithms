import JMapSevenN6BKLocalDifferential
import JMapSevenN6BKLeviContraction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Q484.Projection
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 3000000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type} [Fintype ι]

theorem n6BKHess_eq_leviH (φ : V → ℝ) (x v w : V) :
    n6BKHess φ x v w = n6BKLeviH (fderiv ℝ (fderiv ℝ φ) x) v w := by
  simp only [n6BKHess, n6BKLeviH, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_sub]
  ring

def n6BKWeightedEntry (a : V → ℝ) (M : ℕ) (v : OrthonormalBasis ι ℂ V)
    (y : ι → V → ℂ) (i j : ι) (x : V) : ℂ :=
  let φ := n6FramePotential (fun t => a t ^ M)
  (n6Dbar (n6BKAdj φ (v i) (y i)) x (v j) -
    n6BKAdj φ (v i) (fun t => n6Dbar (y i) t (v j)) x) *
    conj (y j x) * ((a x ^ (2*M) : ℝ) : ℂ)

private theorem n6WeightedPoint (a : V → ℝ) (M : ℕ) (v : OrthonormalBasis ι ℂ V)
    (y : ι → V → ℂ) (x : V) (ha : 0 < a x) (hs : ContDiffAt ℝ 2 a x)
    (hy : ∀ i, ContDiffAt ℝ 2 (y i) x) (c : ℝ) (hc : 0 < c)
    (base : ∀ w : V, c * ‖w‖ ^ 2 ≤ n6FrameLevi a x w) :
    c * M * (∑ i, ‖y i x‖ ^ 2 * a x ^ (2*M)) ≤
      (∑ i, ∑ j, n6BKWeightedEntry a M v y i j x).re := by
  let φ := n6FramePotential (fun t => a t ^ M)
  let D := fderiv ℝ (fderiv ℝ φ) x
  have entry (i j : ι) :
      n6BKWeightedEntry a M v y i j x =
      n6BKLeviH D (v j) (v i) * y i x * conj (y j x) * ((a x ^ (2*M) : ℝ) : ℂ) := by
    unfold n6BKWeightedEntry
    dsimp only
    rw [(n6BKLocalDifferential a (y i) M x ha hs (hy i)).1 (v j) (v i),
      n6BKHess_eq_leviH]
  simp only [entry, ← Finset.sum_mul]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (n6BKLeviContraction a x ha hs c hc base M v (fun i => y i x)).2
    (pow_nonneg ha.le _)

variable [MeasurableSpace V]

/- N6Kodaira, line 854. At the curvature argument of n6BKCommutator_lower
   specialize μ to the geometric measure, v to the flat frame, a to its
   metric norm, M to the original tensor exponent and y to the geometric
   coefficient representatives. Supply ha, hs, hy from the local frames,
   hc and base from the positive metric, hpair and hnorm from the actual
   weighted representatives. Identify the integrated products and squares
   with the real Hilbert pairings and norms before applying that lemma.
   The geometric identifications and adjoint integration by parts remain
   to be discharged at that call and checked with the original declaration. -/
theorem n6IntegratedCurvature (μ : Measure V) (a : V → ℝ) (M : ℕ)
    (v : OrthonormalBasis ι ℂ V) (y : ι → V → ℂ)
    (ha : ∀ x, 0 < a x) (hs : ∀ x, ContDiffAt ℝ 2 a x)
    (hy : ∀ i x, ContDiffAt ℝ 2 (y i) x) (c : ℝ) (hc : 0 < c)
    (base : ∀ x w : V, c * ‖w‖ ^ 2 ≤ n6FrameLevi a x w)
    (hpair : ∀ i j, Integrable (n6BKWeightedEntry a M v y i j) μ)
    (hnorm : ∀ i, Integrable (fun x => ‖y i x‖ ^ 2 * a x ^ (2*M)) μ) :
    c * M * (∑ i, ∫ x, ‖y i x‖ ^ 2 * a x ^ (2*M) ∂μ) ≤
      (∑ i, ∑ j, ∫ x, n6BKWeightedEntry a M v y i j x ∂μ).re := by
  let F := n6BKWeightedEntry a M v y
  let G := fun (i : ι) (x : V) => ‖y i x‖ ^ 2 * a x ^ (2*M)
  have row (i : ι) : Integrable (fun x => ∑ j, F i j x) μ :=
    integrable_finsetSum Finset.univ (f := F i) (fun j _ => hpair i j)
  have total : Integrable (fun x => ∑ i, ∑ j, F i j x) μ :=
    integrable_finsetSum Finset.univ (f := fun i x => ∑ j, F i j x) (fun i _ => row i)
  have squares : Integrable (fun x => ∑ i, G i x) μ :=
    integrable_finsetSum Finset.univ (f := G) (fun i _ => hnorm i)
  have point : ∀ x, c * M * (∑ i, G i x) ≤ (∑ i, ∑ j, F i j x).re :=
    fun x => n6WeightedPoint a M v y x (ha x) (hs x) (fun i => hy i x) c hc (base x)
  have h := integral_mono (squares.const_mul (c * (M : ℝ))) total.re point
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := G) (fun i _ => hnorm i),
    integral_re total, integral_finsetSum Finset.univ (f := fun i x => ∑ j, F i j x)
      (fun i _ => row i)] at h
  have rows (i : ι) : (∫ x, ∑ j, F i j x ∂μ) = ∑ j, ∫ x, F i j x ∂μ :=
    integral_finsetSum Finset.univ (f := F i) (fun j _ => hpair i j)
  simp only [rows] at h
  exact h

#print axioms n6IntegratedCurvature
end
end Q484.Projection
