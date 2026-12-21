import JN27ElevenPoint

namespace Q484.Katz.ModelData
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

/-- Every zero on the indicated disc is transcendental, independently of
the existence and uniqueness assertion of Mohajer's Example 7.7. -/
theorem eleven_unique_from_example
    (windows : G.entry76Windows) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      G.ordinary W → G.value W = 0 → W.j ≠ 0 → W.j ≠ 1728 →
      Function.Surjective (Int.cast : ℤ → R W))
    (trace : G.entry76TraceInput)
    (hunique : ∃! j : ℚ_[11], G.elevenZeroAt j) :
    (∃! j : ℚ_[11], G.elevenZeroAt j ∧ Transcendental ℚ j) ∧
    (∀ j : ℚ_[11], IsAlgebraic ℚ j → ¬ G.elevenZeroAt j) := by
  have ht : ∀ j : ℚ_[11], G.elevenZeroAt j → Transcendental ℚ j :=
    fun _ hj => G.entry76_eleven_point_external windows formula R act geometry sb83 trace hj
  obtain ⟨j, hj, hu⟩ := hunique
  exact ⟨⟨j, ⟨hj, ht j hj⟩, fun k hk => hu k hk.1⟩, fun k hk hz => ht k hz hk⟩
end Q484.Katz.ModelData
