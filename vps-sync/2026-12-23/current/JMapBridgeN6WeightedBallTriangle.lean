import Mathlib

namespace Q484.Arch
open MeasureTheory Metric
set_option maxHeartbeats 2400000

private theorem n6BallNormIdentity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : MemLp f 2 μ) :
    Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ := by
  have eq : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [real_inner_self_eq_norm_sq, hx]
  rw [eq, Real.sqrt_sq (norm_nonneg _)]

/- N6Mean, TeX 842–881. 在 n6MeanFactoredJetOperator 的 sectionEst 调用处，
用同一中心、半径 κ/M 和局部度量代入 c、r、a，P、V 分别代入原代表与
修正代表。父卡须补实际连续性、两项独立预算以及差与截面代表的识别。 -/
theorem n6WeightedBallTriangle {g : ℕ} (c : Fin g → ℂ) (r : ℝ)
    (a : (Fin g → ℂ) → ℝ) (P V : (Fin g → ℂ) → ℂ) (M : ℕ)
    (ha : ContinuousOn a (closedBall c r)) (hP : ContinuousOn P (closedBall c r))
    (hV : ContinuousOn V (closedBall c r)) :
    let N := fun F : (Fin g → ℂ) → ℂ =>
      Real.sqrt (∫ x in closedBall c r, a x ^ (2*M) * ‖F x‖ ^ 2)
    N (fun x => P x - V x) ≤ N P + N V ∧
    ∀ U W : ℝ, N P ≤ U → N V ≤ W → N (fun x => P x - V x) ≤ U + W := by
  intro N
  let μ : Measure (Fin g → ℂ) := volume.restrict (closedBall c r)
  let T := fun (F : (Fin g → ℂ) → ℂ) (x : Fin g → ℂ) => (a x ^ M : ℝ) • F x
  have mem (F : (Fin g → ℂ) → ℂ) (h : ContinuousOn F (closedBall c r)) :
      MemLp (T F) 2 μ := by
    have hc : ContinuousOn (T F) (closedBall c r) := (ha.pow M).smul h
    have hs := isCompact_closedBall c r
    apply (memLp_two_iff_integrable_sq_norm
      (hc.aestronglyMeasurable_of_isCompact (μ := volume) hs hs.measurableSet)).mpr
    exact (hc.norm.pow 2).integrableOn_compact hs
  have form (F : (Fin g → ℂ) → ℂ) :
      N F = Real.sqrt (∫ x, ‖T F x‖ ^ 2 ∂μ) := by
    unfold N
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards with x
    simp only [T, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [Nat.mul_comm 2 M, pow_mul]
  have tri : N (fun x => P x - V x) ≤ N P + N V := by
    have sub : T (fun x => P x - V x) = T P - T V := by
      funext x
      exact smul_sub _ _ _
    have hp := mem P hP
    have hv := mem V hV
    rw [form, form P, form V, sub, n6BallNormIdentity (hp.sub hv),
      n6BallNormIdentity hp, n6BallNormIdentity hv, MemLp.toLp_sub]
    exact norm_sub_le _ _
  exact ⟨tri, fun _ _ hp hv => tri.trans (add_le_add hp hv)⟩

#print axioms n6WeightedBallTriangle
end Q484.Arch
