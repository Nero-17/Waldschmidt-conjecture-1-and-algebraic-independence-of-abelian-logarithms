import JMapBridgeN6WeightedParts

namespace Q484.Projection
open MeasureTheory
open scoped InnerProductSpace ContDiff ComplexConjugate

/- N6Kodaira 在 N6CreationJet 的 adj 局部化步骤按方向 w 调用本引理。
   用真实局部框架与截断核代入 F、L，用度量和体积代入 a、M、μ，
   核对光滑性、紧支、D 与 A 的坐标公式及两项加权积分表示。
   回接全局 adj 仍需拼合各片，annihilation 和 rel 由原几何输入另证。 -/
theorem n6LocalizedWeightedAdjoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D A L : E →ₗ[ℝ] E)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure]
    (a : V → ℝ) (M : ℕ) (w : V) (ha : ∀ x, 0 < a x) (hs : ContDiff ℝ 2 a)
    (F : E →ₗ[ℝ] (V → ℂ)) (smooth : ∀ u, ContDiff ℝ 1 (F u))
    (compact : ∀ u, HasCompactSupport (F (L u)))
    (hD : ∀ u x, F (D (L u)) x = n6Dbar (F (L u)) x w)
    (hA : ∀ v x, F (A v) x = n6BKAdj (n6FramePotential (fun y => a y ^ M)) w (F v) x)
    (pair : ∀ u v, ⟪L u, v⟫_ℝ =
      (∫ x, F (L u) x * conj (F v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ).re)
    (pairD : ∀ u v, ⟪D (L u), v⟫_ℝ =
      (∫ x, F (D (L u)) x * conj (F v x) * ((a x ^ (2*M) : ℝ) : ℂ) ∂μ).re) :
    ∀ u v, ⟪D (L u), v⟫_ℝ = ⟪L u, A v⟫_ℝ := by
  intro u v
  rw [pairD u v, pair u (A v), funext (hD u), funext (hA v)]
  exact congrArg Complex.re (n6WeightedParts μ a M (F (L u)) (F v) w ha hs
    (smooth (L u)) (smooth v) (Or.inl (compact u)))

#print axioms n6LocalizedWeightedAdjoint
end Q484.Projection
