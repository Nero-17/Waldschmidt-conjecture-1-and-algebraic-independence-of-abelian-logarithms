import Q484.HeightFull.SlopeAxis
import Q484.HeightFull.DivisionDistributionAffine
open scoped NumberField
namespace Q484.Height

open WeierstrassCurve.Affine
variable {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K] [AddCommGroup E]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]

set_option maxHeartbeats 1500000 in
theorem affine_slope_vary (x y : W.Point → K)
    (cx : ∀ u v h, x (.some u v h) = u) (cy : ∀ u v h, y (.some u v h) = v)
    (p : W.Point) (hp : p ≠ 0) (c : K) :
    ∃ q : W.Point, q ≠ 0 ∧ p + q ≠ 0 ∧ W.slope (x p) (x q) (y p) (y q) ≠ c := by
  have neg : x (-p) = x p := by
    cases p with
    | zero => exact (hp rfl).elim
    | some u v h => rw [Point.neg_some,cx,cx]
  by_contra! h
  have line (t : K) (ht : t ≠ 0) :
      (y p + c*t)^2 + W.a₁*(x p+t)*(y p+c*t) + W.a₃*(y p+c*t) =
        (x p+t)^3 + W.a₂*(x p+t)^2 + W.a₄*(x p+t) + W.a₆ := by
    obtain ⟨v,hv⟩ := Q484.Crystal.affine_exists_y W (x p+t)
    let q : W.Point := .some (x p+t) v hv
    have hx : x q = x p+t := cx _ _ _
    have hy : y q = v := cy _ _ _
    have hn : x p ≠ x q := by rw [hx]; simpa using ht
    have hq : p + q ≠ 0 := by
      intro he
      exact hn (by rw [show q = -p from eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he),neg])
    have hm := h q (by unfold q; intro e; cases e) hq
    simp only [WeierstrassCurve.Affine.slope,ite_eq_right hn] at hm
    have e := (div_eq_iff (sub_ne_zero.mpr hn)).mp hm
    rw [hx,hy] at e
    rw [show y p + c*t = v by linear_combination e]
    exact (W.equation_iff ..).mp hv.1
  have h₁ := line 1 one_ne_zero
  have h₂ := line 2 two_ne_zero
  have h₃ := line 3 (by norm_num)
  have h₄ := line 4 (by norm_num)
  have bad : (6 : K) = 0 := by linear_combination h₁ - 3*h₂ + 3*h₃ - h₄
  norm_num at bad

theorem affine_axis_completion
    (π : E →+ W.Point) (onto : Function.Surjective π) (b : E → K)
    (x y : W.Point → K)
    (cx : ∀ u v h, x (.some u v h) = u) (cy : ∀ u v h, y (.some u v h) = v)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (W.slope (x (π a)) (x (π d)) (y (π a)) (y (π d)) + W.a₁/2)) :
    ∃ B : E → K, (∀ a, π a ≠ 0 → B a = b a) ∧
      (∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
        B (a+d) = B a + B d - (W.slope (x (π a)) (x (π d)) (y (π a)) (y (π d)) + W.a₁/2)) ∧
      ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → B (a+d) = B a + B d := by
  have : Infinite W.Point := Infinite.of_surjective x (by
    intro u
    obtain ⟨v,hv⟩ := Q484.Crystal.affine_exists_y W u
    exact ⟨.some u v hv,cx _ _ _⟩)
  refine axis_completion π onto b (fun p q => W.slope (x p) (x q) (y p) (y q))
    W.a₁ law x ?_ W.a₂ ?_ (affine_slope_vary W x y cx cy)
  · intro p np
    cases p with
    | zero => exact (np rfl).elim
    | some u v h => rw [Point.neg_some,cx,cx]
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

theorem valuation_affine_completion (O : ValuationSubring K)
    (h₁ : W.a₁ ∈ O) (h₂ : W.a₂ ∈ O) (h₃ : W.a₃ ∈ O) (h₄ : W.a₄ ∈ O) (h₆ : W.a₆ ∈ O)
    (π : E →+ W.Point) (onto : Function.Surjective π) (b : E → K)
    (x y : W.Point → K)
    (cx : ∀ u v h, x (.some u v h) = u) (cy : ∀ u v h, y (.some u v h) = v)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (W.slope (x (π a)) (x (π d)) (y (π a)) (y (π d)) + W.a₁/2)) :
    ∃ B : E → K, (∀ a, π a ≠ 0 → B a = b a) ∧ ∀ a d,
      (B (a+d) - shiftedSlopeTerm O x y W.a₁ (π (a+d))) -
        ((B a - shiftedSlopeTerm O x y W.a₁ (π a)) +
          (B d - shiftedSlopeTerm O x y W.a₁ (π d))) ∈ O := by
  obtain ⟨B,off,law',axis⟩ := affine_axis_completion W π onto b x y cx cy law
  exact ⟨B,off,valuation_corrected_affine O W h₁ h₂ h₃ h₄ h₆ π onto B x y cx cy law' axis⟩

end Q484.Height
