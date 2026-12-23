import JMapSevenN6BKLocalDifferential
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Q484.Projection
noncomputable section
open Complex MeasureTheory
open scoped ContDiff ComplexConjugate
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem n6WeightDirection (b : V → ℝ) (v : V → ℂ) (x z : V)
    (hb : DifferentiableAt ℝ b x) (hp : b x ≠ 0) (hv : DifferentiableAt ℝ v x) :
    fderiv ℝ (fun y => conj (v y) * (b y : ℂ)) x z =
      (conj (fderiv ℝ v x z) - conj (v x) *
        (fderiv ℝ (fun y => -Real.log (b y)) x z : ℂ)) * (b x : ℂ) := by
  have hd := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hv.hasFDerivAt).mul
    (Complex.ofRealCLM.hasFDerivAt.comp x hb.hasFDerivAt)
  have h₁ : fderiv ℝ (fun y => conj (v y) * (b y : ℂ)) x z =
      conj (v x) * (fderiv ℝ b x z : ℂ) + (b x : ℂ) * conj (fderiv ℝ v x z) :=
    congrArg (fun L : V →L[ℝ] ℂ => L z) hd.fderiv
  have h₂ : fderiv ℝ (fun y => -Real.log (b y)) x z =
      -((b x)⁻¹ * fderiv ℝ b x z) :=
    congrArg (fun L : V →L[ℝ] ℝ => L z) (hb.hasFDerivAt.log hp).neg.fderiv
  rw [h₁,h₂,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_inv]
  have hn : (b x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  field_simp
  <;> ring

variable [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]

private theorem n6ProductIntegral {f g : V → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport f ∨ HasCompactSupport g) :
    Integrable (fun x => f x * g x) μ := by
  apply (hf.mul hg).integrable_of_hasCompactSupport
  rcases hc with h | h
  · exact h.mul_right
  · exact h.mul_left

private theorem n6TwoDirections (u g : V → ℂ) (w : V)
    (hu : ContDiff ℝ 1 u) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport u ∨ HasCompactSupport g) :
    (∫ x, (2:ℂ)⁻¹ * (fderiv ℝ u x w * g x + I * (fderiv ℝ u x (I • w) * g x)) ∂μ) =
      ∫ x, (-(2:ℂ)⁻¹) * (u x * fderiv ℝ g x w + I * (u x * fderiv ℝ g x (I • w))) ∂μ := by
  have left (z : V) : Integrable (fun x => fderiv ℝ u x z * g x) μ :=
    n6ProductIntegral μ ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
      hg.continuous (hc.imp (fun h => h.fderiv_apply ℝ z) id)
  have right (z : V) : Integrable (fun x => u x * fderiv ℝ g x z) μ :=
    n6ProductIntegral μ hu.continuous ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.imp id (fun h => h.fderiv_apply ℝ z))
  have parts (z : V) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := g) (v := z) (left z) (right z)
    (n6ProductIntegral μ hu.continuous hg.continuous hc)
    (fun x _ => hu.differentiable one_ne_zero x) (fun x _ => hg.differentiable one_ne_zero x)
  rw [integral_const_mul,integral_const_mul,
    integral_add (left w) ((left (I • w)).const_mul I),
    integral_add (right w) ((right (I • w)).const_mul I),
    integral_const_mul,integral_const_mul,parts w,parts (I • w)]
  ring

/- N6Kodaira, adjoint input of n6BKCommutator. On a frame chart use the
actual metric a, volume μ, direction w and coefficient functions u,v.
The chart regularity, positivity and compact support below must be supplied
by the frame and cutoff constructions. Global gluing, boundary terms and
the closed operator domains remain separate obligations. -/
theorem n6WeightedParts (a : V → ℝ) (M : ℕ) (u v : V → ℂ) (w : V)
    (ha : ∀ x, 0 < a x) (hs : ContDiff ℝ 2 a)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport u ∨ HasCompactSupport v) :
    let φ := n6FramePotential (fun y => a y ^ M)
    (∫ x, n6Dbar u x w * conj (v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ) =
      ∫ x, u x * conj (n6BKAdj φ w v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ := by
  intro φ
  let b := fun x => (a x ^ M)^2
  let g := fun x => conj (v x) * (b x : ℂ)
  have hb : ContDiff ℝ 1 b := ((hs.pow M).pow 2).of_le (by norm_num)
  have hg : ContDiff ℝ 1 g :=
    (Complex.conjCLE.contDiff.comp hv).mul (Complex.ofRealCLM.contDiff.comp hb)
  have hc' : HasCompactSupport u ∨ HasCompactSupport g := by
    refine hc.imp id ?_
    intro h
    have hconj : HasCompactSupport (fun x => conj (v x)) :=
      h.comp_left (g := fun z : ℂ => conj z) (map_zero (starRingEnd ℂ))
    exact hconj.mul_right (f' := fun x => (b x : ℂ))
  have dir (x z : V) : fderiv ℝ g x z =
      (conj (fderiv ℝ v x z) - conj (v x) * (fderiv ℝ φ x z : ℂ)) * (b x : ℂ) :=
    n6WeightDirection b v x z (hb.differentiable one_ne_zero x)
      (pow_ne_zero 2 (pow_ne_zero M (ha x).ne')) (hv.differentiable one_ne_zero x)
  have wt (x : V) : a x ^ (2*M) = b x := by simp only [b,Nat.mul_comm 2 M,pow_mul]
  refine Eq.trans ?_ ((n6TwoDirections μ u g w hu hg hc').trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    have bar : n6Dbar u x w =
        (2:ℂ)⁻¹ * (fderiv ℝ u x w + I * fderiv ℝ u x (I • w)) := by
      change (2:ℝ)⁻¹ • (fderiv ℝ u x w + I * fderiv ℝ u x (I • w)) = _
      rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    rw [bar,wt]
    dsimp only [g]
    ring
  · apply integral_congr_ae
    filter_upwards with x
    rw [dir,dir,wt]
    simp only [n6BKAdj,n6BKPartial,n6BKWeight,map_add,map_neg,map_mul,map_sub,
      map_inv₀,map_ofNat,Complex.conj_I,Complex.conj_ofReal]
    ring

#print axioms n6WeightedParts
end
end Q484.Projection
