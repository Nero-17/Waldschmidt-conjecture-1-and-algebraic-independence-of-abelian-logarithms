import Q484.CMGrid25.ModelPoint
import Q484.Rank.EndTensor

namespace Q484.Signed
open Q484.Height Q484.Rank WeierstrassCurve.Affine
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq K] [DecidableEq L]
    {V : WeierstrassCurve.Affine K} {W : WeierstrassCurve.Affine L}

def cmModelReceive (e : V.baseChange L = W) : Point (V.baseChange L) ≃+ W.Point := by
  subst W
  exact AddEquiv.refl _

theorem cmModelReceive_apply (e : V.baseChange L = W) (z : Point (V.baseChange L)) :
    cmModelReceive e z = (e ▸ z : W.Point) := by
  subst W
  rfl

theorem cm_model_independent {I C : Type*} [Field C] [Module C (TensorProduct ℤ ℚ W.Point)]
    (e : V.baseChange L = W) (Q : I → V.Point) (P : I → W.Point)
    (he : ∀ i, (e ▸ weierstrassBasePoint V L (Q i) : W.Point) = P i)
    (hi : LinearIndependent C (fun i => rationalTensor W.Point (P i))) :
    LinearIndependent C (fun i => rationalTensor W.Point
      ((cmModelReceive e).toAddMonoidHom (weierstrassBasePoint V L (Q i)))) := by
  have eq (i : I) : (cmModelReceive e).toAddMonoidHom (weierstrassBasePoint V L (Q i)) =
      P i := (cmModelReceive_apply e _).trans (he i)
  simpa only [eq] using hi

end
end Q484.Signed
