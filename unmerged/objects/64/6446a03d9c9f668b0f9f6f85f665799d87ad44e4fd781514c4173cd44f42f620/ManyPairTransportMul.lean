import Q484.JointCrystal.CurveBoxDual
import Q484.JointCrystal.ManyNodeBox
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper
theorem manyPairTransportMul {S : Type} [Fintype S] [DecidableEq S] {N d : ℕ}
    (h : Fin d ≃ Letter S) (ρ δ : CoordinateAut (Letter S) N)
    (y : Fin d → ZMod N) :
    (curveBoxTransport (manyNodeBoxMatrix N h (ρ*δ)).val (manyNodeBoxMatrix N h (ρ*δ)).isUnit).toEquiv y =
    (curveBoxTransport (manyNodeBoxMatrix N h ρ).val (manyNodeBoxMatrix N h ρ).isUnit).toEquiv
      ((curveBoxTransport (manyNodeBoxMatrix N h δ).val (manyNodeBoxMatrix N h δ).isUnit).toEquiv y) := by
  change (manyNodeBoxMatrix N h (ρ*δ)).val.mulVec y =
    (manyNodeBoxMatrix N h ρ).val.mulVec ((manyNodeBoxMatrix N h δ).val.mulVec y)
  rw [Matrix.mulVec_mulVec]
  suffices he : (manyNodeBoxMatrix N h ρ).val * (manyNodeBoxMatrix N h δ).val =
      (manyNodeBoxMatrix N h (ρ*δ)).val by rw [he]
  ext i j
  rw [Matrix.mul_apply]
  refine (Equiv.sum_comp h (fun l => LinearMap.toMatrix' ρ.toLinearMap (h i) l *
    LinearMap.toMatrix' δ.toLinearMap l (h j))).trans ?_
  rw [← Matrix.mul_apply,← LinearMap.toMatrix'_comp]
  rfl
#print axioms manyPairTransportMul
end Q484.JointCrystal
