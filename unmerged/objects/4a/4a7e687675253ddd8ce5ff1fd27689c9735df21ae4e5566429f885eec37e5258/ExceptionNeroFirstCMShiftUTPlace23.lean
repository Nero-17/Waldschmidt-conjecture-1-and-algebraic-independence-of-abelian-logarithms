import Q484.Crystal.ExceptionNeroFirstCMShiftSameN7
import Q484.Crystal.ExceptionNeroFirstCMShiftActualUT23
import Q484.Crystal.ExceptionNeroFirstCMShiftActualPlaceN7

open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftUTPlace23 {F L K H : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [CharZero K]
    [AddCommGroup H] [Module K H]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3) :
    let v := σ ((-w-1)/2)
    let hv : v^2+v+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    ∀ (π : K), π^2=v-1 →
    letI := firstCMCurveEllipticN7 v hv
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ cm : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology,
    let g := (traceTransportBasis W).equiv.trans cm.symm
    let V := traceAffineCoords W W (Classical.choose (firstCMShiftReal v hv)) () ()
    let U := g.toLinearMap.comp (V.comp g.symm.toLinearMap)
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) := by
  intro v hv π hp W P cm g V U
  letI : (firstCMCurve v).IsElliptic := firstCMCurveEllipticN7 v hv
  let e := (traceTransportBasis W).equiv
  let Q := Classical.choose (firstCMShiftReal v hv)
  have hs : P.homologyMap () () = Q.homologyMap () () := firstCMShiftSame v π hv hp
  have hg (x : K × K) : cm (g x) = e x := cm.apply_symm_apply _
  have act (x : K × K) : cm (U (g x)) = P.homologyMap () () (cm (g x)) := by
    have hu : U (g x) = g (V x) := congrArg (fun t => g (V t)) (g.symm_apply_apply x)
    rw [hu, hg, hg, hs]
    exact e.apply_symm_apply (Q.homologyMap () () (e x))
  exact ⟨act (1,0),act (0,1)⟩

#print axioms firstCMShiftUTPlace23
end Q484.Crystal.NeroFirstCopy
