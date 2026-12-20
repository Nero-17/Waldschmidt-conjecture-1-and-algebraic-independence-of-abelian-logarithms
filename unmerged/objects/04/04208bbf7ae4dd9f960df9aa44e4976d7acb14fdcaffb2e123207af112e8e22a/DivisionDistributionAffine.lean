import Q484.HeightFull.DivisionDistributionOutside
import Q484.HeightFull.ValuationSlopeGlobal

namespace Q484.Height
open WeierstrassCurve.Affine
variable {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K] [AddCommGroup E]
    (O : ValuationSubring K) (W : WeierstrassCurve.Affine K) [W.IsElliptic]

theorem valuation_corrected_affine
    (h₁ : W.a₁ ∈ O) (h₂ : W.a₂ ∈ O) (h₃ : W.a₃ ∈ O) (h₄ : W.a₄ ∈ O) (h₆ : W.a₆ ∈ O)
    (π : E →+ W.Point) (onto : Function.Surjective π) (b : E → K)
    (x y : W.Point → K)
    (cx : ∀ u v h, x (.some u v h) = u) (cy : ∀ u v h, y (.some u v h) = v)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (W.slope (x (π a)) (x (π d)) (y (π a)) (y (π d)) + W.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (a d : E) :
    (b (a+d) - shiftedSlopeTerm O x y W.a₁ (π (a+d))) -
      ((b a - shiftedSlopeTerm O x y W.a₁ (π a)) +
        (b d - shiftedSlopeTerm O x y W.a₁ (π d))) ∈ O := by
  obtain ⟨s,hs,xs⟩ := outside_affine_point O W x cx
  refine valuation_corrected_add O h₁ h₂ h₃ h₄ h₆ π onto b
    (fun p q => W.slope (x p) (x q) (y p) (y q)) law axis x y ?_ ?_ ?_ ?_ ?_ hs xs a d
  · intro p np
    cases p with
    | zero => exact (np rfl).elim
    | some u v h =>
      rw [cx,cy]
      exact (W.equation_iff ..).mp h.1
  · intro p np
    cases p with
    | zero => exact (np rfl).elim
    | some u v h => rw [Point.neg_some,cx,cx]
  · intro p q _ _ hn
    simp only [WeierstrassCurve.Affine.slope, if_neg hn]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
  · intro p q np nq nr
    cases p with
    | zero => exact (np rfl).elim
    | some u v h =>
      cases q with
      | zero => exact (nq rfl).elim
      | some r t g =>
        have hn : ¬ (u = r ∧ v = W.negY r t) := by
          intro he
          apply nr
          have e : Point.some u v h = -Point.some r t g := by
            rw [Point.neg_some,Point.some.injEq]
            exact he
          rw [e, neg_add_cancel]
        rw [Point.add_some hn]
        simp only [cx,cy,addX]
        ring
  · intro p np
    cases p with
    | zero => exact (np rfl).elim
    | some u v h =>
      rw [Point.neg_some,cy,cy,cx,negY]
      ring

end Q484.Height
