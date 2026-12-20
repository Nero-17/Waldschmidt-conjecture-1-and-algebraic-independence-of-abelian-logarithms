import Q484.Curve.MilneBase
import Q484.Curve.ModelBaseObject

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Curve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] (A : AbelianVariety K) (L : Type) [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L]

theorem jinMultiplyBase (N : ℕ) :
    (modelBaseObject A L).multiplication (N:ℤ) =
      (Over.pullback (fieldSpecMap K L)).map (A.multiplication (N:ℤ)) :=
  multiplication_base_change L A (N:ℤ)

def jinBasePoints : A.pointsOver L ≃+ (modelBaseObject A L).points where
  toFun x := Additive.ofMul (ambientBasePoint x.toMul)
  invFun y := Additive.ofMul (ambientForgetPoint y.toMul)
  left_inv x := congrArg Additive.ofMul ((ambientPointEquiv A.variety L).left_inv x.toMul)
  right_inv y := congrArg Additive.ofMul ((ambientPointEquiv A.variety L).right_inv y.toMul)
  map_add' x y := congrArg Additive.ofMul (ambientBasePoint_mul x.toMul y.toMul)

def jinBaseLabel {W : WeierstrassCurve.Affine K} [DecidableEq L]
    (b : A.pointsOver L ≃+ (W.baseChange L).Point) :
    (modelBaseObject A L).points ≃+ (W.baseChange L).Point :=
  (jinBasePoints A L).symm.trans b

private theorem jinLabelAux {G H B : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup B]
    (e : G ≃+ H) (b : G ≃+ B) (x : G) (N : ℕ) :
    b (e.symm ((N:ℤ) • e x)) = N • b x := by
  rw [natCast_zsmul,map_nsmul,AddEquiv.symm_apply_apply,map_nsmul]

theorem jinBaseLabel_mul {W : WeierstrassCurve.Affine K} [DecidableEq L]
    (b : A.pointsOver L ≃+ (W.baseChange L).Point) (x : A.pointsOver L) (N : ℕ) :
    jinBaseLabel A L b (Additive.ofMul (ambientBasePoint x.toMul ≫
      (Over.pullback (fieldSpecMap K L)).map (A.multiplication (N:ℤ)))) = N • b x := by
  rw [← jinMultiplyBase]
  change jinBaseLabel A L b (Additive.ofMul ((jinBasePoints A L x).toMul ≫
    (modelBaseObject A L).multiplication (N:ℤ))) = _
  rw [AbelianVariety.multiplication_apply]
  change b ((jinBasePoints A L).symm ((N:ℤ) • jinBasePoints A L x)) = _
  exact jinLabelAux (jinBasePoints A L) b x N

#print axioms jinMultiplyBase
#print axioms jinBaseLabel_mul
end
end Q484.JointCrystal
