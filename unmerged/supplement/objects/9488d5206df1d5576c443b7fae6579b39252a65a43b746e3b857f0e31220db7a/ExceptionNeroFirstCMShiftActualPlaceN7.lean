import Q484.Crystal.ExceptionNeroFirstCMShiftRealPlaceN7
import Q484.Crystal.ExceptionNeroFirstCMShiftRawPlaceN7
import Q484.Crystal.ExceptionNeroFirstCMShiftActualRawN7
import Q484.Crystal.ExceptionNeroFirstCMShiftActualRowsN7
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftActualPlaceN7 {F L K H : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [CharZero K] [AddCommGroup H] [Module K H]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
:
    let v := σ ((-w-1)/2)
    let hv : v^2+v+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
    let hz := (firstCMShiftRealPlaceN7 BV σ lift hlift w hw).2.2
    letI : (firstCMCurve z).IsElliptic :=
      (Classical.choose_spec (firstCMPlaceModel BV σ lift hlift w hw).2.2).2.2.1
    let T := traceAffineCoords (firstCMCurve z) (firstCMCurve z)
      (Classical.choose (firstCMShiftReal z hz)) () ()
    ∀ (π : K), π^2=v-1 →
    letI := firstCMCurveEllipticN7 v hv
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ (cm : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology)
      (U : Module.End K H),
    let g := (traceTransportBasis W).equiv.trans cm.symm
    ∀ j : (BV × BV) →ₛₗ[lift.comp BV.toSubring.subtype] H,
    j (1,0) = g (1,0) → j (0,1) = g (0,1) →
    j (T (1,0)) = U (j (1,0)) → j (T (0,1)) = U (j (0,1)) →
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) := by
  intro v hv z hz T π hp
  letI : (firstCMCurve z).IsElliptic :=
    (Classical.choose_spec (firstCMPlaceModel BV σ lift hlift w hw).2.2).2.2.1
  refine firstCMShiftRawPlaceN7 (H := H) BV σ lift hlift w hw (LinearEquiv.refl BV (BV × BV)) T π hp ?_
  intro n h
  letI := firstCMMapGood BV (algebraMap BV (firstCMLevelRing BV n)) _ h
  have pair := firstCMShiftActualRowsN7 z hz (algebraMap BV (firstCMLevelRing BV n) z) h rfl
  exact firstCMShiftActualRawN7 T _ h (n+1) (firstCMLevelNil BV n) pair.1 pair.2
#print axioms firstCMShiftActualPlaceN7
end Q484.Crystal.NeroFirstCopy
