import Q484.Katz.Entry76External

namespace Q484.Katz.ModelData
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

/-- Every zero on the indicated disc is transcendental, independently of
the existence and uniqueness assertion of Mohajer's Example 7.7. -/
theorem entry76_eleven_point_external
    (windows : G.entry76Windows) (formula : G.Mohajer71)
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (geometry : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      entry76Geometry W (act W))
    (sb83 : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      G.ordinary W → G.value W = 0 → W.j ≠ 0 → W.j ≠ 1728 →
      Function.Surjective (Int.cast : ℤ → R W))
    (trace : G.entry76TraceInput)
    {j : ℚ_[11]} (hj : G.elevenZeroAt j) : Transcendental ℚ j := by
  have ht := G.frob11_of_goodReductionTrace (G.entry76_trace_input trace)
  have horb := G.entry76_orbits windows
  obtain ⟨⟨z,rfl⟩,hz⟩ := hj
  obtain ⟨h₀,h₁⟩ := elevenAvoidsMap (PadicComplex 11) z
  have h := G.entry76_zero_classification (G.entry76_formula (by decide) formula)
    (fun x y ha => (horb x y ha).1) R act
    (fun W _ => entry76_geometry W (act W) (geometry W)) sb83
    ((G.zeros h₀ h₁).mpr ⟨G.ordinary_eleven ht z,hz⟩)
  intro ha
  exact ((h.resolve_left h₀).resolve_left h₁)
    (ha.isIntegral.map (IsScalarTower.toAlgHom ℚ ℚ_[11] (PadicComplex 11))).isAlgebraic

#print axioms entry76_eleven_point_external
end Q484.Katz.ModelData
