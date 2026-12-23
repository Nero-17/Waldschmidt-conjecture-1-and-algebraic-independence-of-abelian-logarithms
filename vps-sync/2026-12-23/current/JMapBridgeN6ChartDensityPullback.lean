import JMapBridgeN6InverseChartMeasure

namespace Q484.Arch
open MeasureTheory Metric Filter

/-- Pull back a change of representative before squaring the local norm. -/
theorem n6ChartDensityPullback {X : Type*} [MeasurableSpace X] {d : ℕ}
    {μ : Measure X} {τ : (Fin d → ℂ) → X} {c : Fin d → ℂ} {r : ℝ}
    (hτ : Measurable τ) (hdom : (volume.restrict (closedBall c r)).map τ ≤ μ)
    {f g : X → ℂ} (hfg : f =ᵐ[μ] g)
    (a : (Fin d → ℂ) → ℝ) (M : ℕ) (F : (Fin d → ℂ) → ℂ)
    (hF : ∀ᵐ y ∂volume.restrict (closedBall c r), a y ^ M * ‖F y‖ = ‖f (τ y)‖) :
    ∀ᵐ y ∂volume.restrict (closedBall c r), a y ^ (2*M) * ‖F y‖^2 = ‖g (τ y)‖^2 := by
  have hm : ∀ᵐ x ∂(volume.restrict (closedBall c r)).map τ, f x = g x :=
    hfg.filter_mono (ae_mono hdom)
  have he : ∀ᵐ y ∂volume.restrict (closedBall c r), f (τ y) = g (τ y) :=
    ae_of_ae_map hτ.aemeasurable hm
  filter_upwards [hF, he] with y hy heq
  rw [Nat.mul_comm 2 M, pow_mul, ← mul_pow, hy, heq]

/- N6Mean，TeX 842–881。在 n6CoreGeometricOperator 的 charts 参数处调用
n6ChartDensityPair，取 r = κ / M、a = metric，Gp 和 Gv 分别取 gP 和 gV
的范数平方。由原截面和修正项的代表关系给出 hP,hV。用实际体积图、
逆图及球包含消去 atlas 的前七项，用该图上真实的局部平凡化给出
repP,repV 及最后两条局部范数公式。积分界、正则性与后续截面识别
仍由父项提供，原件回接后重验。 -/
theorem n6ChartDensityPair {X I : Type*} [MeasurableSpace X] {d : ℕ}
    (μ : Measure X) (center : I → Fin d → ℂ) (r : ℝ)
    (a : (Fin d → ℂ) → ℝ) (M : ℕ)
    (repP repV : I → (Fin d → ℂ) → ℂ)
    {fP gP fV gV : X → ℂ} (hP : fP =ᵐ[μ] gP) (hV : fV =ᵐ[μ] gV)
    (atlas : ∀ x, ∃ (A : Set X) (D : Set (Fin d → ℂ))
        (z : X → Fin d → ℂ) (τ : (Fin d → ℂ) → X),
      MeasurableSet A ∧ MeasurableSet D ∧ Measurable z ∧ Measurable τ ∧
      (μ.restrict A).map z = volume.restrict D ∧ (∀ y ∈ A, τ (z y) = y) ∧
      closedBall (center x) r ⊆ D ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) r), a y^M * ‖repP x y‖ = ‖fP (τ y)‖) ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) r), a y^M * ‖repV x y‖ = ‖fV (τ y)‖)) :
    ∀ x, ∃ (A : Set X) (D : Set (Fin d → ℂ))
        (z : X → Fin d → ℂ) (τ : (Fin d → ℂ) → X),
      MeasurableSet A ∧ MeasurableSet D ∧ Measurable z ∧ Measurable τ ∧
      (μ.restrict A).map z = volume.restrict D ∧ (∀ y ∈ A, τ (z y) = y) ∧
      closedBall (center x) r ⊆ D ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) r),
        a y^(2*M) * ‖repP x y‖^2 ≤ ‖gP (τ y)‖^2) ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) r),
        a y^(2*M) * ‖repV x y‖^2 ≤ ‖gV (τ y)‖^2) := by
  intro x
  obtain ⟨A,D,z,τ,hA,hD,hz,hτ,vol,inv,sub,p,v⟩ := atlas x
  have dom := (n6InverseChartMeasure μ A D z τ hA hD hz hτ vol inv (center x) r sub).1
  refine ⟨A,D,z,τ,hA,hD,hz,hτ,vol,inv,sub,?_,?_⟩
  · exact (n6ChartDensityPullback hτ dom hP a M (repP x) p).mono fun _ h => h.le
  · exact (n6ChartDensityPullback hτ dom hV a M (repV x) v).mono fun _ h => h.le

#print axioms n6ChartDensityPullback
#print axioms n6ChartDensityPair
end Q484.Arch
