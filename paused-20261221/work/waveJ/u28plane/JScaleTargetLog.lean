import JOrdinaryAppTarget
namespace Q484.Spectral
theorem scaleTargetLogBound {T : ImageTarget} (ht : T.ordinary)
    {S : Type} [Fintype S] (y : S → T.Y) (D : S → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ordinaryLogCost T y D V ≤ (M : WithBot ℝ) ↔ T.cost S y D V ≤ M := by
  classical
  by_cases h : V = 0
  · subst V
    simp [ordinaryLogCost,ht.zero,hM]
  · simp [ordinaryLogCost,h]
end Q484.Spectral
