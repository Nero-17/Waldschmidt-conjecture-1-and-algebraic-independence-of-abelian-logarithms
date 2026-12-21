import Q484.Crystal.ExceptionNeroFirstCMShiftReadRowsN7
import Q484.Crystal.ExceptionNeroFirstCMShiftSeparateN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftNatPDN7 {O K H : Type} [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [AddCommGroup H] [Module K H]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (v π : K) (hv : v^2+v+1=0) [(firstCMCurve v).IsElliptic]
    (ev : algebraMap O K z = v) (hp : π^2=v-1)
    (R : ℕ → Type) [∀ n, CommRing (R n)] [∀ n, Algebra O (R n)]
    (sep : ∀ x y : O, (∀ n, algebraMap O (R n) x = algebraMap O (R n) y) → x = y)
    (u : ∀ n, R n) (hu : ∀ n, (u n)^2+u n+1=0)
    [∀ n, (firstCMCurve (u n)).IsElliptic] (eu : ∀ n, algebraMap O (R n) z = u n)
    (A : Matrix (Fin 2) (Fin 2) O)
    (a : ℕ → ℕ) (ha : ∀ n, (3:R n)^(a n)=0)
    (read : ∀ n, firstCMShiftReadN7 (u n) (hu n) (a n) (ha n) (A.map (algebraMap O (R n)))) :
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ (cm : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology)
      (U : Module.End K H),
    let g := (traceTransportBasis W).equiv.trans cm.symm
    A.map (algebraMap O K) = traceTransportRowMatrix
      (g.symm.toLinearMap.comp (U.comp g.toLinearMap)) →
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) := by
  exact firstCMShiftSeparateN7 z hz v π hv ev hp R sep u hu eu A
    (fun n => firstCMShiftReadRowsN7 (u n) (hu n) (a n) (ha n) _ (read n))
#print axioms firstCMShiftNatPDN7
end Q484.Crystal.NeroFirstCopy