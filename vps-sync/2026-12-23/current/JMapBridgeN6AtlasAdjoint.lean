import JMapBridgeN6FrameSupportParts
import JMapBridgeN6FrameLocalizationIdentity
import JMapBridgeN6LocalizationSumAdjoint

namespace Q484.PackSeven
open Q484.Projection MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace

/- N6Kodaira: use n6AtlasAdjoint for adj in n6CreationJet. Supply the
   actual core D,A and the frame coordinates F on the finite atlas Ω,
   their separation, partition χ and localization L. The chart extensions,
   support, weight regularity, differential identities on Ω and the two
   restricted volume pairings must be proved for this same geometry.
   The core annihilation and commutator relations remain separate. -/
theorem n6AtlasAdjoint {I E α : Type*} [Fintype α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V]
    (D A : I → E →ₗ[ℝ] E) (μ₀ : Measure V) [μ₀.IsAddHaarMeasure]
    (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (hΩ : ∀ k, MeasurableSet (Ω k))
    (sep : ∀ u, (∀ k x, x ∈ Ω k → F k u x = 0) → u = 0)
    (L : α → E →ₗ[ℝ] E) (χ : α → α → V → ℝ)
    (act : ∀ k l u x, x ∈ Ω k → F k (L l u) x = (χ k l x : ℂ) * F k u x)
    (part : ∀ k x, x ∈ Ω k → ∑ l, χ k l x = 1)
    (M : ℕ) (a : α → V → ℝ) (w : α → I → V)
    (ha : ∀ k x, 0 < a k x) (hs : ∀ k, ContDiff ℝ 2 (a k))
    (smooth : ∀ k u, ContDiff ℝ 1 (F k u))
    (compact : ∀ k u, HasCompactSupport (F k (L k u)))
    (support : ∀ k u, tsupport (F k (L k u)) ⊆ Ω k)
    (coordD : ∀ k i u x, x ∈ Ω k → F k (D i u) x = n6Dbar (F k u) x (w k i))
    (coordA : ∀ k i v x, x ∈ Ω k → F k (A i v) x =
      n6BKAdj (n6FramePotential (fun y => a k y ^ M)) (w k i) (F k v) x)
    (pair : ∀ k u v, ⟪L k u, v⟫_ℝ =
      (∫ x in Ω k, F k (L k u) x * conj (F k v x) *
        ((a k x ^ (2*M) : ℝ) : ℂ) ∂μ₀).re)
    (pairD : ∀ k i u v, ⟪D i (L k u), v⟫_ℝ =
      (∫ x in Ω k, F k (D i (L k u)) x * conj (F k v x) *
        ((a k x ^ (2*M) : ℝ) : ℂ) ∂μ₀).re) :
    ∀ i u v, ⟪D i u, v⟫_ℝ = ⟪u, A i v⟫_ℝ := by
  have partition := n6FrameLocalizationIdentity F Ω sep L χ act part
  have localAdj (k : α) (i : I) (u v : E) :
      ⟪D i (L k u), v⟫_ℝ = ⟪L k u, A i v⟫_ℝ := by
    rw [pairD k i u v, pair k u (A i v)]
    exact congrArg Complex.re (n6FrameSupportParts μ₀ (a k) M (F k (L k u)) (F k v)
      (w k i) (ha k) (hs k) (smooth k (L k u)) (smooth k v) (compact k u)
      (Ω k) (hΩ k) (support k u) (F k (D i (L k u))) (F k (A i v))
      (coordD k i (L k u)) (coordA k i v))
  exact (n6LocalizationSumAdjoint D A L partition localAdj).1

#print axioms n6AtlasAdjoint
end Q484.PackSeven
