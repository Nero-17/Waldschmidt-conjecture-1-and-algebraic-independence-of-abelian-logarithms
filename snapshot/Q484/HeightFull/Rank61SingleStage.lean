import Q484.HeightFull.SameCurveAugment
import Q484.Height.StageGrid

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem rank61SingleStage (r : ℕ) (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j l : ℕ)
    (prev : ∀ i < j, H i ≤ ((2^(l^4) : ℕ) : ℤ) ∧ ε i ≤ ((2:ℝ)^(2*l^5))⁻¹) :
    let w := markNormalized row col e n U v z 0 0
    let h := selectTensor ℂ (2*r) (pureCoordinates (2*r) w)
    let forms := stageForms (symmetryForms (SingleCol I J) (2*r)) h H ε j
    let d := Fintype.card (Fin (2*r) → SingleCol I J)
    let δ := ((2:ℝ)^(2*l^5))⁻¹
    diagonalTensor ℂ (2*r) h = pureCoordinates (2*r) w ∧
    ∃ (rows : ℕ) (T : ((Fin (2*r) → SingleCol I J) → ℂ) →ₗ[ℂ] (Fin rows → ℂ))
      (E : (Fin rows → ℂ) →ₗ[ℂ] ((Fin (2*r) → SingleCol I J) → ℂ))
      (A : Matrix (Fin rows) (Fin rows) ℂ) (R : ℝ),
      (∀ x, T x = 0 → x ∈ equationSpace ℂ forms) ∧
      (∀ y, T (E y) = A.mulVec y) ∧
      (∀ y, ‖E y‖ ≤ ‖y‖) ∧ 1 ≤ ‖A.det‖ ∧ 0 ≤ R ∧
      (∀ i k, ‖A.adjugate i k‖ ≤ R) ∧ ‖T h‖ ≤ δ ∧
      (rows : ℝ) * (R * δ) ≤
        (d : ℝ) * ((d.factorial : ℝ) * (((2^(l^4) : ℕ) : ℝ)+1)^d * δ) := by
  intro w h forms d δ
  have hw : (w ∘ selectCol) ∘ collapseCol = w := by
    funext i
    cases i <;> rfl
  constructor
  · change diagonalTensor ℂ (2*r) (pureCoordinates (2*r) (w ∘ selectCol)) = _
    rw [diagonalTensor_pure, hw]
  · exact stage_pivot _ _ H ε j (2^(l^4)) δ (pure_stage_hs (2*r) (w ∘ selectCol))
      (pure_stage_hb (2*r) (w ∘ selectCol) _ _ _ _
        (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) _))
        (fun i hi => (prev i hi).1))
      (by unfold δ; positivity) (fun i hi => (prev i hi).2)

#print axioms rank61SingleStage
end Q484.Height
