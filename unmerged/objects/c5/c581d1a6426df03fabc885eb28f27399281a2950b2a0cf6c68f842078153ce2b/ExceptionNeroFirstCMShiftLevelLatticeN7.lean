import Q484.Crystal.ExceptionNeroFirstCMLevelNatPD
import Q484.Crystal.ExceptionNeroFirstCMShiftLatticeBaseN7
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftLevelLatticeN7 {F L K H : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [CharZero K] [AddCommGroup H] [Module K H]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    {D : Type} [AddCommGroup D] [Module BV D]
    (b : (BV × BV) ≃ₗ[BV] D) (T : Module.End BV D) :
    let A := traceTransportRowMatrix (b.symm.toLinearMap.comp (T.comp b.toLinearMap))
    let v := σ ((-w-1)/2)
    let hv : v^2+v+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
    ∀ (π : K), π^2=v-1 →
    (∀ n (h : (algebraMap BV (firstCMLevelRing BV n) z)^2 + algebraMap BV (firstCMLevelRing BV n) z + 1 = 0),
      letI := firstCMMapGood BV (algebraMap BV (firstCMLevelRing BV n)) _ h
      firstCMShiftReadN7 (algebraMap BV (firstCMLevelRing BV n) z) h (n+1) (firstCMLevelNil BV n)
        (A.map (algebraMap BV (firstCMLevelRing BV n)))) →
    letI := firstCMCurveEllipticN7 v hv
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ (cm : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology)
      (U : Module.End K H),
    let g := (traceTransportBasis W).equiv.trans cm.symm
    ∀ j : D →ₛₗ[lift.comp BV.toSubring.subtype] H,
    j (b (1,0)) = g (1,0) → j (b (0,1)) = g (0,1) →
    j (T (b (1,0))) = U (j (b (1,0))) → j (T (b (0,1))) = U (j (b (0,1))) →
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) := by
  intro A v hv z π hp read good W P cm U g j j₀ j₁ t₀ t₁
  letI : Algebra BV K := (lift.comp BV.toSubring.subtype).toAlgebra
  exact firstCMLevelNatPD BV σ lift hlift w hw A π hp read cm U
    (firstCMShiftLatticeBaseN7 b g j T U j₀ j₁ t₀ t₁)
#print axioms firstCMShiftLevelLatticeN7
end Q484.Crystal.NeroFirstCopy