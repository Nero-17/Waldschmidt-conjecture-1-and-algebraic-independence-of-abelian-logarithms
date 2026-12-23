import Mathlib

open MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace Q484.PackSeven
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem n6FlowBoundary (τ : ℝ → X → X) (pres : ∀ t, MeasurePreserving (τ t) μ μ)
    (F G : X → ℂ) (hF : Integrable F μ) (hG : AEStronglyMeasurable G μ)
    (der : ∀ᵐ x ∂μ, HasDerivAt (fun t => F (τ t x)) (G x) (0 : ℝ))
    (B : X → ℝ) (hB : Integrable B μ)
    (dom : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ,
      ‖t⁻¹ • (F (τ t x) - F (τ 0 x))‖ ≤ B x) :
    Integrable G μ ∧ (∫ x, G x ∂μ) = 0 := by
  let Q := fun (t : ℝ) (x : X) => t⁻¹ • (F (τ t x) - F (τ 0 x))
  have hτ (t : ℝ) : Integrable (fun x => F (τ t x)) μ :=
    (pres t).integrable_comp_of_integrable hF
  have meas (t : ℝ) : AEStronglyMeasurable (Q t) μ :=
    ((hτ t |>.sub (hτ 0)).smul t⁻¹).aestronglyMeasurable
  have lim : ∀ᵐ x ∂μ, Tendsto (fun t => Q t x) (𝓝[≠] (0 : ℝ)) (𝓝 (G x)) := by
    filter_upwards [der] with x hx
    simpa only [zero_add,Q] using hx.tendsto_slope_zero
  have inv (t : ℝ) : (∫ x, F (τ t x) ∂μ) = ∫ x, F x ∂μ := by
    have hm : AEStronglyMeasurable F (μ.map (τ t)) := by
      rw [(pres t).map_eq]
      exact hF.aestronglyMeasurable
    rw [← integral_map (pres t).measurable.aemeasurable hm, (pres t).map_eq]
  have cancel (t : ℝ) : (∫ x, Q t x ∂μ) = 0 := by
    unfold Q
    rw [integral_smul,integral_sub (hτ t) (hτ 0),inv t,inv 0,sub_self,smul_zero]
  constructor
  · obtain ⟨s,hs⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℝ))
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually dom)
    have all : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖Q (s (n+N)) x‖ ≤ B x :=
      ae_all_iff.mpr fun n => hN (n+N) (Nat.le_add_left N n)
    apply hB.mono' hG
    filter_upwards [all,lim] with x hx hlim
    exact le_of_tendsto (hlim.norm.comp (hs.comp (tendsto_add_atTop_nat N)))
      (Eventually.of_forall hx)
  · have conv := tendsto_integral_filter_of_dominated_convergence
      (F := Q) (f := G) B (Eventually.of_forall meas) dom hB lim
    simp only [cancel] at conv
    exact tendsto_nhds_unique conv tendsto_const_nhds

def n6FlowPair (u v : X → ℂ) (a : X → ℝ) (M : ℕ) (x : X) : ℂ :=
  u x * conj (v x) * (a x : ℂ) ^ (2*M)

def n6FlowPairDerivative (u v : X → ℂ) (a : X → ℝ) (M : ℕ)
    (du dv : X → ℂ) (da : X → ℝ) (x : X) : ℂ :=
  (du x * conj (v x) + u x * conj (dv x)) * (a x : ℂ) ^ (2*M) +
    u x * conj (v x) * (((2*M : ℕ) : ℂ) * (a x : ℂ) ^ (2*M-1) * (da x : ℂ))

/- N6Kodaira, TeX 854: invoke n6FlowPairBoundary before splitting the global
adjoint pairing into the two real directional derivatives. Supply the torus
volume μ, translations τ and their identity and invariance proofs, the actual
representatives u,v, metric a, power M and frame direction w. Replace du,dv,da
by their directional derivatives. The compact smooth chart estimates must
discharge hF, hG, derivs, and the common integrable bound B, hB, dom.
This does not construct the geometric representatives or the adjoint. -/
theorem n6FlowPairBoundary {V : Type*} [AddCommGroup V] [Module ℂ V]
    [IsFiniteMeasure μ] (w : V) (τ : V → ℝ → X → X)
    (u v : X → ℂ) (a : X → ℝ) (M : ℕ)
    (du dv : V → X → ℂ) (da : V → X → ℝ) (B : X → ℝ) (hB : Integrable B μ)
    (hF : Integrable (n6FlowPair u v a M) μ)
    (pres : ∀ d ∈ ({w, Complex.I • w} : Set V), ∀ t, MeasurePreserving (τ d t) μ μ)
    (identity : ∀ d ∈ ({w, Complex.I • w} : Set V), ∀ x, τ d 0 x = x)
    (hG : ∀ d ∈ ({w, Complex.I • w} : Set V),
      AEStronglyMeasurable (n6FlowPairDerivative u v a M (du d) (dv d) (da d)) μ)
    (derivs : ∀ d ∈ ({w, Complex.I • w} : Set V), ∀ᵐ x ∂μ,
      HasDerivAt (fun t => u (τ d t x)) (du d x) 0 ∧
      HasDerivAt (fun t => v (τ d t x)) (dv d x) 0 ∧
      HasDerivAt (fun t => a (τ d t x)) (da d x) 0)
    (dom : ∀ d ∈ ({w, Complex.I • w} : Set V), ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ,
      ‖t⁻¹ • (n6FlowPair u v a M (τ d t x) - n6FlowPair u v a M x)‖ ≤ B x) :
    let G := fun d => n6FlowPairDerivative u v a M (du d) (dv d) (da d)
    (Integrable (G w) μ ∧ (∫ x, G w x ∂μ) = 0) ∧
    (Integrable (G (Complex.I • w)) μ ∧ (∫ x, G (Complex.I • w) x ∂μ) = 0) := by
  intro G
  have each (d : V) (hd : d ∈ ({w, Complex.I • w} : Set V)) :
      Integrable (G d) μ ∧ (∫ x, G d x ∂μ) = 0 := by
    refine n6FlowBoundary (τ d) (pres d hd) _ _ hF (hG d hd) ?_ B hB ?_
    · filter_upwards [derivs d hd] with x hx
      have h := (hx.1.mul hx.2.1.star).mul (hx.2.2.ofReal_comp.pow (2*M))
      simp only [Pi.mul_apply, Pi.pow_apply, identity d hd] at h
      exact h
    · simpa only [identity d hd] using dom d hd
  exact ⟨each w (by simp), each (Complex.I • w) (by simp)⟩

#print axioms n6FlowBoundary
#print axioms n6FlowPairBoundary
end
end Q484.PackSeven
