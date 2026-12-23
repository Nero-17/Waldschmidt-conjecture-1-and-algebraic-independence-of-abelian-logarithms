import JMapSevenN6PowerLevi
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic

namespace Q484.Projection
open Filter Topology Complex
open scoped ContDiff
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem n6GaugeDir {φ : V → ℝ} {x : V} (h : ContDiffAt ℝ 2 φ x) (v : V) :
    HasFDerivAt (fun y => fderiv ℝ φ y v) ((fderiv ℝ (fderiv ℝ φ) x).flip v) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ φ) x := h.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
    (hd.differentiableAt (by norm_num)).hasFDerivAt

private theorem n6GaugeHessian {φ ψ : V → ℝ} {f : V → ℂ} {x : V}
    (ha : ContDiffAt ℝ 2 φ x) (hb : ContDiffAt ℝ 2 ψ x) (hf : AnalyticAt ℂ f x)
    (hg : ∀ᶠ y in 𝓝 x, ψ y = φ y + (f y).re) (v u : V) :
    fderiv ℝ (fderiv ℝ ψ) x u v = fderiv ℝ (fderiv ℝ φ) x u v +
      (fderiv ℂ (fderiv ℂ f) x u v).re := by
  have loc : ψ =ᶠ[𝓝 x] (fun y => φ y + (f y).re) := hg
  have first : (fun y => fderiv ℝ ψ y v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ φ y v + (fderiv ℂ f y v).re) := by
    filter_upwards [loc.eventuallyEq_nhds, ha.eventually (by norm_num),
      hf.eventually_analyticAt] with y hy hφ hfy
    have da := (hφ.differentiableAt (by norm_num)).hasFDerivAt
    have df := Complex.reCLM.hasFDerivAt.comp y
      (hfy.differentiableAt.hasFDerivAt.restrictScalars ℝ)
    have db := (da.add df).congr_of_eventuallyEq hy
    exact congrArg (fun L : V →L[ℝ] ℝ => L v) db.fderiv
  have dc : HasFDerivAt (fun y => fderiv ℂ f y v)
      ((fderiv ℂ (fderiv ℂ f) x).flip v) x :=
    (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp x
      hf.fderiv.differentiableAt.hasFDerivAt
  have dr := Complex.reCLM.hasFDerivAt.comp x (dc.restrictScalars ℝ)
  have total := ((n6GaugeDir ha v).add dr).congr_of_eventuallyEq first
  exact congrArg (fun L : V →L[ℝ] ℝ => L u) ((n6GaugeDir hb v).unique total)

/- N6Kodaira 在局部标架重叠处调用 n6FrameLeviGauge。
原图须提供标架模长 a,b 的正性与二阶光滑性，并构造过渡函数的局部
全纯对数 f（含势函数归一化因子），证明 hf 与 hg 后方可转移 Levi 界。
本引理只用 x 附近的势差，不要求全局对数。 -/
theorem n6FrameLeviGauge (a b : V → ℝ) (x : V)
    (ha : 0 < a x) (hb : 0 < b x)
    (sa : ContDiffAt ℝ 2 a x) (sb : ContDiffAt ℝ 2 b x)
    (f : V → ℂ) (hf : AnalyticAt ℂ f x)
    (hg : ∀ᶠ y in 𝓝 x, n6FramePotential b y = n6FramePotential a y + (f y).re) :
    ∀ v : V, n6FrameLevi b x v = n6FrameLevi a x v := by
  have pa : ContDiffAt ℝ 2 (n6FramePotential a) x :=
    ((sa.pow 2).log (pow_ne_zero 2 ha.ne')).neg
  have pb : ContDiffAt ℝ 2 (n6FramePotential b) x :=
    ((sb.pow 2).log (pow_ne_zero 2 hb.ne')).neg
  intro v
  have cancel : fderiv ℂ (fderiv ℂ f) x (I • v) (I • v) =
      -(fderiv ℂ (fderiv ℂ f) x v v) := by
    let B := fderiv ℂ (fderiv ℂ f) x
    change B (I • v) (I • v) = -(B v v)
    rw [map_smul B I v]
    change I • (B v (I • v)) = -(B v v)
    rw [map_smul (B v) I v, smul_smul, I_mul_I, neg_one_smul]
  simp only [n6FrameLevi, n6GaugeHessian pa pb hf hg, cancel, Complex.neg_re]
  ring

#print axioms n6FrameLeviGauge
end Q484.Projection
