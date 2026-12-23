import JMapBridgeN6IntegratedCurvature
import JMapBridgeN6CoreTripleNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

namespace Q484.Projection
noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 4000000

variable {V I J : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [MeasurableSpace V]
    [Fintype I] [Fintype J]
    {E H U W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private def n6ChartPair (a : V → ℝ) (M : ℕ) (f g : V → ℂ) (x : V) : ℂ :=
  f x * conj (g x) * ((a x ^ (2*M) : ℝ) : ℂ)

private theorem n6PairL1 (μ : Measure V) (a : V → ℝ) (M : ℕ) (f g : V → ℂ)
    (hf : MemLp (fun x => f x * ((a x ^ M : ℝ) : ℂ)) 2 μ)
    (hg : MemLp (fun x => g x * ((a x ^ M : ℝ) : ℂ)) 2 μ) :
    Integrable (n6ChartPair a M f g) μ := by
  have eq : n6ChartPair a M f g =
      (fun x => f x * ((a x ^ M : ℝ) : ℂ)) *
        star (fun x => g x * ((a x ^ M : ℝ) : ℂ)) := by
    funext x
    change f x * conj (g x) * ((a x ^ (2*M) : ℝ) : ℂ) =
      f x * ((a x ^ M : ℝ) : ℂ) * conj (g x * ((a x ^ M : ℝ) : ℂ))
    rw [Nat.mul_comm 2 M,pow_mul,map_mul,Complex.conj_ofReal]
    simp only [Complex.ofReal_pow]
    ring
  rw [eq]
  exact hf.integrable_mul hg.star

private theorem n6SquareL1 (μ : Measure V) (a : V → ℝ) (M : ℕ) (f : V → ℂ)
    (hf : MemLp (fun x => f x * ((a x ^ M : ℝ) : ℂ)) 2 μ) :
    Integrable (fun x => ‖f x‖^2 * a x^(2*M)) μ := by
  have eq : (fun x => ‖f x‖^2 * a x^(2*M)) =
      fun x => (n6ChartPair a M f f x).re := by
    funext x
    simp only [Complex.sq_norm,Complex.normSq_apply,n6ChartPair,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [eq]
  exact (n6PairL1 μ a M f f hf hf).re

private theorem n6ChartPolar (μ : Measure V) (a : V → ℝ) (M : ℕ)
    (R : E →ₗ[ℝ] (V → ℂ))
    (lp : ∀ u, MemLp (fun x => R u x * ((a x ^ M : ℝ) : ℂ)) 2 μ)
    (u w : E) :
    (∫ x, ‖R (u+w) x‖^2 * a x^(2*M) ∂μ) =
      (∫ x, ‖R u x‖^2 * a x^(2*M) ∂μ) +
      2 * (∫ x, n6ChartPair a M (R u) (R w) x ∂μ).re +
      (∫ x, ‖R w x‖^2 * a x^(2*M) ∂μ) := by
  let p := n6ChartPair a M (R u) (R w)
  have hp : Integrable p μ := n6PairL1 μ a M _ _ (lp u) (lp w)
  have hp' : Integrable (fun x => (p x).re) μ := hp.re
  have ep : (∫ x, (p x).re ∂μ) = (∫ x, p x ∂μ).re := integral_re hp
  have hu := n6SquareL1 μ a M (R u) (lp u)
  have hw := n6SquareL1 μ a M (R w) (lp w)
  have eq : (fun x => ‖R (u+w) x‖^2 * a x^(2*M)) =
      fun x => ‖R u x‖^2 * a x^(2*M) + 2 * (p x).re + ‖R w x‖^2 * a x^(2*M) := by
    funext x
    simp only [map_add,Pi.add_apply,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
      Complex.add_im,p,n6ChartPair,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im]
    ring
  have hu' : Integrable (fun x => ‖R u x‖^2 * a x^(2*M) + 2 * (p x).re) μ :=
    hu.add (hp'.const_mul 2)
  rw [eq,integral_add hu' hw,integral_add hu (hp'.const_mul 2),
    integral_const_mul,ep]

private theorem n6RealSum {α : Type} [Fintype α] (f : α → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum Complex.reCLM f Finset.univ

/- N6Kodaira at the geometric core. Supply the actual chart measures, frame
metrics, coefficients R, their differentiation laws and weighted L² isometry
from the atlas. The geometric integration by parts supplies adj. Supply dense
for the same graph S and kernel K, then establish regularity of T f before the
pointwise estimate. No commutator identity in the Hilbert norm is assumed. -/
theorem n6RepresentedCoreCurvature [CompleteSpace H] [CompleteSpace U] [CompleteSpace W]
    (D A : I → E →ₗ[ℝ] E)
    (ιH : PiLp 2 (fun _ : I => E) →ₗᵢ[ℝ] H)
    (ιU : E →ₗᵢ[ℝ] U)
    (ιW : PiLp 2 (fun _ : I × I => E) →ₗᵢ[ℝ] W)
    (S : Submodule ℝ (WithLp 2 (U × H))) (hS : IsClosed (S : Set (WithLp 2 (U × H))))
    (K : Submodule ℝ H) (hK : IsClosed (K : Set H))
    (rangeK : ∀ p : WithLp 2 (U × H), p ∈ S → p.snd ∈ K)
    (c : ℝ) (M : ℕ) (hc : 0 < c) (hM : 0 < M)
    (adj : ∀ i (u w : E), ⟪D i u, w⟫_ℝ = ⟪u, A i w⟫_ℝ)
    (μ : J → Measure V) (a : J → V → ℝ) (v : J → OrthonormalBasis I ℂ V)
    (R : J → E →ₗ[ℝ] (V → ℂ))
    (ha : ∀ l x, 0 < a l x) (hs : ∀ l x, ContDiffAt ℝ 2 (a l) x)
    (base : ∀ l x w, c * ‖w‖^2 ≤ n6FrameLevi (a l) x w)
    (smooth : ∀ l u x, ContDiffAt ℝ 2 (R l u) x)
    (rd : ∀ l i u, R l (D i u) = fun x => n6Dbar (R l u) x (v l i))
    (ra : ∀ l i u, R l (A i u) =
      n6BKAdj (n6FramePotential (fun x => a l x ^ M)) (v l i) (R l u))
    (norm : ∀ u, ‖u‖^2 = ∑ l, ∫ x, ‖R l u x‖^2 * a l x^(2*M) ∂(μ l))
    (lp : ∀ l u, MemLp (fun x => R l u x * ((a l x ^ M : ℝ) : ℂ)) 2 (μ l))
    (dense : ∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) →
      (y,z,(0 : W)) ∈ closure (Set.range fun w : I → E =>
        (n6CoreForm ιH w,n6CoreAdj A ιU w,n6CoreAlt D ιW w))) :
    (∀ y : I → E, c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ) ∧
    (∀ w : I → E, c * (M : ℝ) * ‖n6CoreForm ιH w‖ ^ 2 ≤
      ‖n6CoreAdj A ιU w‖ ^ 2 + ‖n6CoreAlt D ιW w‖ ^ 2) ∧
    (∀ y ∈ K, ∀ z : U, (∀ p ∈ S, ⟪y,p.snd⟫_ℝ = ⟪z,p.fst⟫_ℝ) →
      c * (M : ℝ) * ‖y‖ ^ 2 ≤ ‖z‖ ^ 2) ∧
    ∃ T : H →L[ℝ] U, T 0 = 0 ∧
      (∀ f : H, Real.sqrt (c * (M : ℝ)) * ‖T f‖ ≤ ‖f‖) ∧
      ∀ f ∈ K, WithLp.toLp 2 (T f,f) ∈ S ∧
        (∀ u : U, WithLp.toLp 2 (u,(0 : H)) ∈ S → ⟪T f,u⟫_ℝ = 0) ∧
        ∀ u : U, WithLp.toLp 2 (u,f) ∈ S →
          ‖T f‖ ≤ ‖u‖ ∧ ‖u‖ ^ 2 = ‖T f‖ ^ 2 + ‖u - T f‖ ^ 2 ∧
          (‖u‖ = ‖T f‖ ↔ u = T f) := by
  let pair := fun l u w => n6ChartPair (a l) M (R l u) (R l w)
  have polar (u w : E) : ⟪u,w⟫_ℝ = ∑ l, (∫ x, pair l u w x ∂(μ l)).re := by
    have e := norm (u+w)
    rw [norm_add_sq_real,norm u,norm w] at e
    have eq := fun l => n6ChartPolar (μ l) (a l) M (R l) (lp l) u w
    simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum] at e
    unfold pair
    linarith only [e]
  have curvature (y : I → E) : c * (M : ℝ) * (∑ i, ‖y i‖ ^ 2) ≤
      ∑ i, ∑ j, ⟪D j (A i (y i)) - A i (D j (y i)), y j⟫_ℝ := by
    let Z := fun i j => D j (A i (y i)) - A i (D j (y i))
    let B := fun l => n6BKWeightedEntry (a l) M (v l) (fun i => R l (y i))
    have entry (l i j) : B l i j = pair l (Z i j) (y j) := by
      funext x
      simp only [pair,Z,n6ChartPair,map_sub,Pi.sub_apply,rd,ra,B,n6BKWeightedEntry]
    have localBound (l : J) :
        c * (M : ℝ) * (∑ i, ∫ x, ‖R l (y i) x‖^2 * a l x^(2*M) ∂(μ l)) ≤
          ∑ i, ∑ j, (∫ x, pair l (Z i j) (y j) x ∂(μ l)).re := by
      have hp (i j : I) : Integrable (B l i j) (μ l) := by
        rw [entry]
        exact n6PairL1 (μ l) (a l) M _ _ (lp l (Z i j)) (lp l (y j))
      have bound := n6IntegratedCurvature (μ l) (a l) M (v l) (fun i => R l (y i))
        (ha l) (hs l) (fun i => smooth l (y i)) c hc (base l) hp
        (fun i => n6SquareL1 (μ l) (a l) M _ (lp l (y i)))
      refine bound.trans_eq ?_
      change (∑ i, ∑ j, ∫ x, B l i j x ∂(μ l)).re = _
      simp only [n6RealSum,entry]
    simp_rw [norm,polar]
    rw [Finset.sum_comm,Finset.mul_sum]
    refine (Finset.sum_le_sum fun l _ => localBound l).trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  exact ⟨curvature,n6CoreTripleSolution D A ιH ιU ιW S hS K hK rangeK c M hc hM adj
    curvature dense⟩

#print axioms n6RepresentedCoreCurvature
end
end Q484.Projection
