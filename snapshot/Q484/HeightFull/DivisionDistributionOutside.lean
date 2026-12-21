import Q484.Crystal.InfPoints
import Q484.HeightFull.DivisionDistributionMixed

namespace Q484.Height
open WeierstrassCurve.Affine
variable {K E : Type} [Field K] [IsAlgClosed K] [DecidableEq K] [AddCommGroup E]
    (O : ValuationSubring K) (W : WeierstrassCurve.Affine K) [W.IsElliptic]

theorem outside_affine_point (x : W.Point → K)
    (coord : ∀ u v h, x (.some u v h) = u) :
    ∃ s : W.Point, s ≠ 0 ∧ x s ∈ O := by
  obtain ⟨v,h⟩ := Q484.Crystal.affine_exists_y W 0
  exact ⟨.some 0 v h, (fun e => by cases e), by rw [coord]; exact O.toSubring.zero_mem⟩

theorem formal_slope_affine
    (h₁ : W.a₁ ∈ O) (h₂ : W.a₂ ∈ O) (h₃ : W.a₃ ∈ O) (h₄ : W.a₄ ∈ O) (h₆ : W.a₆ ∈ O)
    (π : E →+ W.Point) (onto : Function.Surjective π)
    (b : E → K) (m : W.Point → W.Point → K) (c : K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + c))
    (x y : W.Point → K)
    (cx : ∀ u v h, x (.some u v h) = u) (cy : ∀ u v h, y (.some u v h) = v)
    (chord : ∀ a d, a ≠ 0 → d ≠ 0 → x a ≠ x d → m a d*(x a-x d)=y a-y d)
    (sq : ∀ a d, a ≠ 0 → d ≠ 0 → a+d ≠ 0 → (m a d)^2+W.a₁*m a d=x a+x d+x (a+d)+W.a₂)
    {p q : W.Point} (hp : x p ∉ O) (hq : x q ∉ O) (hr : x (p+q) ∉ O)
    (np : p ≠ 0) (nq : q ≠ 0) (nr : p+q ≠ 0) :
    m p q - y p/x p - y q/x q + y (p+q)/x (p+q) ∈ O := by
  obtain ⟨s,hs,xs⟩ := outside_affine_point O W x cx
  refine formal_slope_chart O h₁ h₂ h₃ h₄ h₆ π onto b m c law x y ?_ ?_
    chord sq hs xs hp hq hr np nq nr
  · intro a ha
    cases a with
    | zero => exact (ha rfl).elim
    | some u v h =>
      rw [cx,cy]
      exact (W.equation_iff ..).mp h.1
  · intro a ha
    cases a with
    | zero => exact (ha rfl).elim
    | some u v h =>
      rw [cx]
      exact cx u _ _
end Q484.Height
