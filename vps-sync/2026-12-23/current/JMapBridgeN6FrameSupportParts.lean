import JMapBridgeN6WeightedParts

namespace Q484.Projection
open Complex MeasureTheory
open scoped ContDiff ComplexConjugate

/- N6Kodaira，TeX 842–881。局部伴随公式处以真实图域 Ω、图上体积 μ、
方向 w、度量 a 和张量幂 M 调用 n6FrameSupportParts。以局部框架下
的微分和形式伴随分量代入 p,q，只在 Ω 内证明 hp,hq。实际分割和截断
须给出 hΩ、紧支 hc、支集包含 hsub 以及 u,v 的 C¹ 延拓和正度量的
C² 延拓。父项仍须处理截断导数和图间拼接，回接后重验。 -/
theorem n6FrameSupportParts {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (a : V → ℝ) (M : ℕ) (u v : V → ℂ) (w : V)
    (ha : ∀ x, 0 < a x) (hs : ContDiff ℝ 2 a)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport u) (Ω : Set V) (hΩ : MeasurableSet Ω)
    (hsub : tsupport u ⊆ Ω) (p q : V → ℂ)
    (hp : ∀ x ∈ Ω, p x = n6Dbar u x w)
    (hq : ∀ x ∈ Ω, q x = n6BKAdj (n6FramePotential (fun y => a y ^ M)) w v x) :
    (∫ x in Ω, p x * conj (v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ) =
      ∫ x in Ω, u x * conj (q x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ := by
  let φ := n6FramePotential (fun y => a y ^ M)
  have off (x : V) (hx : x ∉ Ω) : x ∉ tsupport u := fun h => hx (hsub h)
  have bar (x : V) (hx : x ∉ Ω) : n6Dbar u x w = 0 := by
    change (2:ℝ)⁻¹ • (fderiv ℝ u x w + I * fderiv ℝ u x (I • w)) = 0
    simp [fderiv_of_notMem_tsupport ℝ (off x hx)]
  calc
    _ = ∫ x in Ω, n6Dbar u x w * conj (v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ := by
      apply setIntegral_congr_fun hΩ
      intro x hx
      simp only [hp x hx]
    _ = ∫ x, n6Dbar u x w * conj (v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [bar x hx]
    _ = ∫ x, u x * conj (n6BKAdj φ w v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ :=
      n6WeightedParts μ a M u v w ha hs hu hv (Or.inl hc)
    _ = ∫ x in Ω, u x * conj (n6BKAdj φ w v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp [image_eq_zero_of_notMem_tsupport (off x hx)]
    _ = _ := by
      apply setIntegral_congr_fun hΩ
      intro x hx
      simp only [φ, hq x hx]

#print axioms n6FrameSupportParts
end Q484.Projection
