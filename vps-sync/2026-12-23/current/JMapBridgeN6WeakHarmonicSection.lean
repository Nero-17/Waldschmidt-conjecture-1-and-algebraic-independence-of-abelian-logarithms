import JMapBridgeN6DirectCorrectionJet
import JMapBridgeN6DirectSpectralJet

namespace Q484.PackSeven
open MeasureTheory
open Q484.Arch Q484.Smooth Q484.Projection
open scoped InnerProductSpace

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (ιU : E →ₗᵢ[ℝ] U) (L : E →ₗ[ℝ] U)

theorem n6WeakHarmonicLift (denseU : DenseRange ιU)
    (tests : ∀ s : U, (∀ v, ⟪s,L v⟫_ℝ = 0) →
      ∃ u : E, ∀ x : E, ⟪s,ιU x⟫_ℝ = ⟪ιU u,ιU x⟫_ℝ) :
    ∀ s : U, (∀ v, ⟪s,L v⟫_ℝ = 0) → ∃ u : E, s = ιU u := by
  intro s hs
  obtain ⟨u,hu⟩ := tests s hs
  refine ⟨u,?_⟩
  apply ext_inner_right ℝ
  intro y
  exact denseU.induction_on (p := fun t => ⟪s,t⟫_ℝ = ⟪ιU u,t⟫_ℝ) y
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) hu

variable {I X Sec : Type*} [MeasurableSpace X] [AddCommGroup Sec] [Module ℝ Sec]
    (D : I → E →ₗ[ℝ] E) (μ : Measure X) (Jlp : U →ₗᵢ[ℝ] Lp ℂ 2 μ)
    (value : Sec →ₗ[ℝ] (X → ℂ))

theorem n6WeakHarmonicSectionOfLift
    (liftCore : ∀ s : U, (∀ v, ⟪s,L v⟫_ℝ = 0) → ∃ u : E, s = ιU u)
    (closedCore : ∀ u : E, (∀ v, ⟪ιU u,L v⟫_ℝ = 0) → ∀ i, D i u = 0)
    (sections : ∀ u : E, (∀ i, D i u = 0) → ∃ sec : Sec, n6LpRep Jlp (ιU u) (value sec)) :
    ∀ s : U, (∀ v, ⟪s,L v⟫_ℝ = 0) → ∃ sec : Sec, n6LpRep Jlp s (value sec) := by
  intro s hs
  obtain ⟨u,rfl⟩ := liftCore s hs
  exact sections u (closedCore u hs)

/- N6Kodaira 854–859 在 n6DirectCorrectionJet 的 direct 截面分支，
令 s = ιU u - corr du，仍须由真实修正证明 s 与 L 的像正交及修正范数界。
用同一光滑核心、算子、嵌入和测度落实 D,L,ιU,denseU,μ,Jlp,value；
由真实弱正则给 tests，能量恒等式给 closedCore，闭截面识别给 sections。
此处无需 n6DirectSpectralJet 的谱基与增长假设。 -/
theorem n6WeakHarmonicSection (denseU : DenseRange ιU)
    (tests : ∀ s : U, (∀ v, ⟪s,L v⟫_ℝ = 0) →
      ∃ u : E, ∀ x : E, ⟪s,ιU x⟫_ℝ = ⟪ιU u,ιU x⟫_ℝ)
    (closedCore : ∀ u : E, (∀ v, ⟪ιU u,L v⟫_ℝ = 0) → ∀ i, D i u = 0)
    (sections : ∀ u : E, (∀ i, D i u = 0) → ∃ sec : Sec, n6LpRep Jlp (ιU u) (value sec)) :
    ∀ s : U, (∀ v, ⟪s,L v⟫_ℝ = 0) → ∃ sec : Sec, n6LpRep Jlp s (value sec) :=
  n6WeakHarmonicSectionOfLift ιU L D μ Jlp value
    (n6WeakHarmonicLift ιU L denseU tests) closedCore sections

#print axioms n6WeakHarmonicLift
#print axioms n6WeakHarmonicSectionOfLift
#print axioms n6WeakHarmonicSection
end Q484.PackSeven
