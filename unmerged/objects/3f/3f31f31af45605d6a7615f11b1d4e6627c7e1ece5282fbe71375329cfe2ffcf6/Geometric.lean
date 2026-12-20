import Q484.Katz.PointEnd
import Q484.Katz.ShortGeneral
import Q484.Katz.Identification

namespace Q484.Katz
noncomputable section
open Q484.Crystal

variable {F K : Type} [Field F] [NormedField K] [CharZero K] [DecidableEq K]

def potentialGood (W : WeierstrassCurve K) : Prop :=
  ∃ e : WeierstrassCurve.VariableChange K,
    ‖(e • W).a₁‖ ≤ 1 ∧ ‖(e • W).a₂‖ ≤ 1 ∧ ‖(e • W).a₃‖ ≤ 1 ∧
    ‖(e • W).a₄‖ ≤ 1 ∧ ‖(e • W).a₆‖ ≤ 1 ∧ ‖(e • W).Δ‖ = 1

/-- Coordinates are taken in the short basis attached to the model,
with differential dX/(2Y). No period relations are fields of this record. -/
structure ModelData (F K : Type) [Field F] [NormedField K] where
  frobenius : WeierstrassCurve K → Matrix (Fin 2) (Fin 2) K
  comparison : WeierstrassCurve K → Matrix (Fin 2) (Fin 2) K
  lift : WeierstrassCurve K → Matrix (Fin 2) (Fin 2) F
  value : WeierstrassCurve K → K

namespace ModelData
variable (G : ModelData F K)

def ordinary (W : WeierstrassCurve K) : Prop :=
  W.IsElliptic ∧ potentialGood W ∧ ‖(G.frobenius W).det‖ < 1 ∧
    ‖(G.frobenius W).trace‖ = 1

def family : ShortFamily F K where
  ordinary x y := G.ordinary (shortModel x y)
  frob x y := G.frobenius (shortModel x y)
  generator x y := ![G.value (shortModel x y) / 12,1]
  liftFrob x y := G.lift (shortModel x y)
  comparison x y := G.comparison (shortModel x y)
  endRing x y := ↥(geometricEnd (shortModel x y).toAffine)
  ringEnd _ _ := inferInstance

theorem family_value (x y : K) :
    unitValue (G.family.generator x y) = G.value (shortModel x y) := by
  change 12 * ((G.value (shortModel x y) / 12) / 1) = _
  rw [div_one,mul_div_cancel₀ _ (by norm_num : (12 : K) ≠ 0)]

def formula : Prop :=
  ∀ x y, G.ordinary (shortModel x y) →
    unitCoordinate (G.frobenius (shortModel x y)) (G.value (shortModel x y) / 12)

theorem family_slope (hf : G.formula) : G.family.slopeZero := by
  intro x y ho
  obtain ⟨u,hu,h₀,h₁⟩ := hf x y ho
  refine ⟨ho.2.2.1,one_ne_zero,u,hu,?_⟩
  change (G.frobenius (shortModel x y)).mulVec ![G.value (shortModel x y) / 12,1] =
    u • ![G.value (shortModel x y) / 12,1]
  funext i
  fin_cases i
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h₀
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using h₁

end ModelData
end
end Q484.Katz
