import Q484.Katz.ModelEleven
import Q484.Katz.CpEleven
import Q484.Katz.Entry76Zero

namespace Q484.Katz.ModelData
open scoped Classical
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
variable (G : ModelData (algebraicClosure ℚ (PadicComplex 11)) (PadicComplex 11))

theorem entry76_disc_of_classification
    (classification : ∀ {j : PadicComplex 11}, G.family.zeroAt j →
      j = 0 ∨ j = 1728 ∨ Transcendental ℚ j)
    (example77 : ∃! j : ℚ_[11], mohaDisc G.family j) :
    ∃! j : ℚ_[11], mohaDisc G.family j ∧ G.elevenZeroAt j ∧ Transcendental ℚ j := by
  obtain ⟨j,hj,hu⟩ := example77
  refine ⟨j,⟨hj,?_⟩,fun y hy => hu y hy.1⟩
  obtain ⟨z,rfl⟩ := hj.1
  obtain ⟨h₀,h₁⟩ := elevenAvoidsMap (PadicComplex 11) z
  refine ⟨⟨hj.1,((G.zeros h₀ h₁).mp hj.2).2⟩,?_⟩
  have h := classification hj.2
  intro ha
  exact ((h.resolve_left h₀).resolve_left h₁)
    (ha.isIntegral.map (IsScalarTower.toAlgHom ℚ ℚ_[11] (PadicComplex 11))).isAlgebraic

#print axioms entry76_disc_of_classification

theorem entry76_disc (hf : G.formula)
    (horb : ∀ x y, G.family.admissible x y →
      Q484.Crystal.KatzOrbit (algebraicClosure ℚ (PadicComplex 11))
        (G.frobenius (shortModel x y)))
    (R : WeierstrassCurve (PadicComplex 11) → Type*) [∀ W, Ring (R W)]
    (act : ∀ W, R W →+* AddMonoid.End W.toAffine.Point)
    (realize : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      ∀ (f : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point),
      Dᶜ.Finite → regularOn W f D → ∃ a : R W, ∀ x ∈ D, act W a x = f x)
    (sb : ∀ (W : WeierstrassCurve (PadicComplex 11)) [W.IsElliptic],
      G.ordinary W → G.value W = 0 → W.j ≠ 0 → W.j ≠ 1728 →
      Function.Surjective (Int.cast : ℤ → R W))
    (example77 : ∃! j : ℚ_[11], mohaDisc G.family j) :
    ∃! j : ℚ_[11], mohaDisc G.family j ∧ G.elevenZeroAt j ∧ Transcendental ℚ j :=
  G.entry76_disc_of_classification
    (fun {_} hz => G.entry76_zero_classification hf horb R act realize sb hz) example77

#print axioms entry76_disc
end Q484.Katz.ModelData
