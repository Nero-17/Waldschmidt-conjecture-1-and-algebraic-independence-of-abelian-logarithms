import Q484.Katz.GoodFormula

namespace Q484.Katz.ModelData

private theorem unitCoordinate_of_sb {K : Type} [NormedField K]
    {M : Matrix (Fin 2) (Fin 2) K} {c : K}
    (h : ∃ α : K, ‖α‖ = 1 ∧ M.mulVec ![-c,-1] = α • ![-c,-1]) :
    unitCoordinate M c := by
  obtain ⟨α,hu,he⟩ := h
  have hw : (![-c,-1] : Fin 2 → K) 1 ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hc := generator_unitCoordinate hw hu he
  change unitCoordinate M ((-c) / (-1)) at hc
  rwa [neg_div_neg_eq,div_one] at hc

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    (G : ModelData F (PadicComplex p))

/-- Mohajer (7.1), p. 21, for the linear Frobenius iterate after scalar
extension. In the basis (ω, ξ) with ξ = -Xω the generator η - (E₂/12)ω
of Sebbar–Besrour (2.12) and the proof of (8.2) has second coordinate -1.
The scaling witnesses good reduction while ω belongs to the original model. -/
def Mohajer71 : Prop :=
  5 ≤ p → ∀ L : IntermediateField ℚ_[p] (PadicComplex p),
    FiniteDimensional ℚ_[p] L → ∀ x y u : PadicComplex p,
    x ∈ L → y ∈ L → u ∈ L → u ≠ 0 →
    ‖u⁻¹ ^ 4 * x‖ ≤ 1 → ‖u⁻¹ ^ 6 * y‖ ≤ 1 →
    u⁻¹ ^ 12 * (x ^ 3 - 27 * y ^ 2) = 1 →
    G.ordinary (shortModel x y) →
    ∃ α : PadicComplex p, ‖α‖ = 1 ∧
      (G.frobenius (shortModel x y)).mulVec ![-(G.value (shortModel x y) / 12),-1] =
        α • ![-(G.value (shortModel x y) / 12),-1]

theorem entry76_formula (hp : 5 ≤ p) (mohajer : G.Mohajer71) : G.formula := by
  apply G.formula_of_good_models hp
  intro h L hL x y u hx hy hu hn h₄ h₆ hΔ ho
  exact unitCoordinate_of_sb (mohajer h L hL x y u hx hy hu hn h₄ h₆ hΔ ho)

#print axioms entry76_formula
end Q484.Katz.ModelData
