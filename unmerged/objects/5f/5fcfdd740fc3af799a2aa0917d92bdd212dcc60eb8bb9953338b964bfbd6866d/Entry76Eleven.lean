import Q484.Katz.ModelEleven

namespace Q484.Katz.ModelData
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_eleven_of_classification
    (classification : ∀ {j : PadicComplex 11}, G.family.zeroAt j →
      j = 0 ∨ j = 1728 ∨ Transcendental ℚ j)
    (ht : G.frob11)
    (example77 : ∃! j : ℚ_[11], G.elevenZeroAt j) :
    ∃! j : ℚ_[11], G.elevenZeroAt j ∧ Transcendental ℚ j := by
  obtain ⟨j,hj,hu⟩ := example77
  refine ⟨j,⟨hj,?_⟩,fun y hy => hu y hy.1⟩
  obtain ⟨⟨z,rfl⟩,hz⟩ := hj
  obtain ⟨h₀,h₁⟩ := elevenAvoidsMap (PadicComplex 11) z
  have h := classification ((G.zeros h₀ h₁).mpr ⟨G.ordinary_eleven ht z,hz⟩)
  intro ha
  exact ((h.resolve_left h₀).resolve_left h₁)
    (ha.isIntegral.map (IsScalarTower.toAlgHom ℚ ℚ_[11] (PadicComplex 11))).isAlgebraic

#print axioms entry76_eleven_of_classification

end Q484.Katz.ModelData
