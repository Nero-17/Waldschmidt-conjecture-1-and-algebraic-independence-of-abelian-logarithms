import Q484.Crystal.ExceptionNeroFirstCMShiftActualUT23
import Q484.Crystal.ExceptionNeroFirstCMShiftActualPlaceN7

open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true

private theorem applyShiftWitness23 {J : Type*} {A B C D : J → Prop} {P : Prop}
    (s : ∃ j, A j ∧ B j ∧ C j ∧ D j)
    (k : ∀ j, A j → B j → C j → D j → P) : P :=
  s.elim fun j h => k j h.1 h.2.1 h.2.2.1 h.2.2.2

theorem firstCMShiftUTMap23 {F L K H : Type} [Field F] [Field L] [Field K]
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
  let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
  let hz := (firstCMShiftRealPlaceN7 BV σ lift hlift w hw).2.2
  letI : (firstCMCurve z).IsElliptic :=
    (Classical.choose_spec (firstCMPlaceModel BV σ lift hlift w hw).2.2).2.2.1
  letI : Algebra BV K := (lift.comp BV.toSubring.subtype).toAlgebra
  have eq : algebraMap BV K z = v :=
    (firstCMShiftRealPlaceN7 BV σ lift hlift w hw).2.1
  exact applyShiftWitness23
    (firstCMShiftActualUT23 z hz v hv eq g)
    (firstCMShiftActualPlaceN7 BV σ lift hlift w hw π hp cm U)

#print axioms firstCMShiftUTMap23
end Q484.Crystal.NeroFirstCopy
