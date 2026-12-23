import JMapBridgeN6FrameLeviNorm
import JMapBridgeN6FrameLeviGauge
import JMapBridgeN6FrameUnitDirections
import JMapBridgeN6FrameLeviPolar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Q484.PackSeven
open Filter Topology Q484.Projection
open scoped ContDiff InnerProductSpace
set_option maxHeartbeats 2500000

private theorem normalFrameLevi {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (a : V → ℝ) (x z : V) (K₀ b : ℝ) (f : V → ℂ)
    (ha : 0 < a x) (hs : ContDiffAt ℝ 2 a x) (hf : AnalyticAt ℂ f x)
    (pot : ∀ᶠ y in 𝓝 x, n6FramePotential a y = K₀ * ‖y-z‖^2 + b + (f y).re) :
    ∀ v, n6FrameLevi a x v = K₀ * ‖v‖^2 := by
  let ref := fun y : V => Real.exp (-(K₀ * ‖y-z‖^2 + b) / 2)
  have shift : ContDiff ℝ 2 (fun y : V => y - z) := contDiff_id.sub contDiff_const
  have sq : ContDiff ℝ 2 (fun y : V => ‖y-z‖^2) := shift.norm_sq ℂ
  have quad : ContDiff ℝ 2 (fun y : V => K₀ * ‖y-z‖^2 + b) :=
    (contDiff_const.mul sq).add contDiff_const
  have smooth : ContDiff ℝ 2 ref :=
    (quad.neg.div_const 2).exp
  have base (y : V) : n6FramePotential ref y = K₀ * ‖y-z‖^2 + b := by
    unfold n6FramePotential ref
    rw [Real.log_pow,Real.log_exp]
    push_cast
    ring
  have gauge : ∀ᶠ y in 𝓝 x, n6FramePotential a y = n6FramePotential ref y + (f y).re := by
    filter_upwards [pot] with y hy
    rw [base,hy]
  have changeFrame := n6FrameLeviGauge ref a x (Real.exp_pos _) ha smooth.contDiffAt hs f hf gauge
  have normFrame := n6FrameLeviNorm ref x z K₀ b (Eventually.of_forall base)
  exact fun v => (changeFrame v).trans (normFrame v)

/- N6Kodaira, TeX 854. Supply both unitHess and columns to n6AtlasCommutator
using the same diagonal G below. The actual atlas and metric must provide
ha, hs and the local potential formula pot with common K₀. The chart
directions must satisfy hw. The global adjoint and local first derivative
identities are separate inputs to the creation operator argument. -/
theorem n6AtlasNormalCurvature {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {α I : Type*} [Fintype I] [DecidableEq I]
    (Ω : α → Set V) (a : α → V → ℝ) (w : α → I → V) (K₀ : ℝ)
    (ha : ∀ k x, x ∈ Ω k → 0 < a k x)
    (hs : ∀ k x, x ∈ Ω k → ContDiffAt ℝ 2 (a k) x)
    (hw : ∀ k, Orthonormal ℂ (w k))
    (pot : ∀ k x, x ∈ Ω k → ∃ (z : V) (b : ℝ) (f : V → ℂ),
      AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
        n6FramePotential (a k) y = K₀ * ‖y-z‖^2 + b + (f y).re) :
    let G := fun j i : I => if j = i then K₀ else 0
    (∀ k j i x, x ∈ Ω k →
      n6BKHess (n6FramePotential (a k)) x (w k j) (w k i) = (G j i : ℂ)) ∧
    (∀ i, K₀ + ∑ j ∈ Finset.univ.erase i, |G j i| ≤ G i i) := by
  intro G
  constructor
  · intro k j i x hx
    obtain ⟨z,b,f,hf,hpot⟩ := pot k x hx
    have hL := normalFrameLevi (a k) x z K₀ b f (ha k x hx) (hs k x hx) hf hpot
    obtain ⟨plus,rot,_,_⟩ := n6FrameUnitDirections (w k) (hw k) (n6FrameLevi (a k) x) K₀ hL
    have polar := n6FrameLeviPolar (a k) x (ha k x hx) (hs k x hx) (w k j) (w k i)
    refine polar.trans ?_
    rw [plus j i,rot j i]
    by_cases hji : j = i
    · simp [G,hji]
      <;> ring
    · simp [G,hji]
  · intro i
    have off : ∑ j ∈ Finset.univ.erase i, |G j i| = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [G,(Finset.mem_erase.mp hj).1]
    rw [off,add_zero]
    simp [G]

#print axioms n6AtlasNormalCurvature
end Q484.PackSeven
