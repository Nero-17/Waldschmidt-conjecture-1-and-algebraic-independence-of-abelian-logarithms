import Q484.Height.WeierstrassAction

namespace Q484.Height
open WeierstrassCurve.Affine

theorem actionMarkNonzero {I K : Type} [Field K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) (L : Type) [Field L] [Algebra K L] [DecidableEq L]
    (P : I → W.Point) (ind : LinearIndependent ℤ P) :
    ∀ i, weierstrassBasePoint W L (P i) ≠ 0 := by
  intro i h
  apply ind.ne_zero i
  cases he : P i with
  | zero => rfl
  | some x y hxy => rw [he] at h; cases h

#print axioms actionMarkNonzero
end Q484.Height
