import Q484.CrystalFull.TransportDoubleMatrixFinite
import Q484.Crystal.TraceTransportBasis
namespace Q484.Crystal
universe u
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
theorem transport_double_matrix_curve
  {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  (E W : WeierstrassCurve.Affine R) [E.IsElliptic] [W.IsElliptic]


   {V S U H : Type u} [CommRing V] [CommRing S]
  [CommRing U] [CommRing H]
  [Algebra R V] [Algebra R S]
  [Algebra R U] [Algebra R H]
  [Algebra (WeierstrassCurve.Affine.CoordinateRing E) S] [Algebra (pdInfinityRing E) S] [Algebra V S] [Algebra (pdAffineIntersection E) S] [Algebra (pdInfinityRing E) V]
  [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing E) S] [IsScalarTower R (pdInfinityRing E) S] [IsScalarTower R V S]
  [IsScalarTower R (pdAffineIntersection E) S] [IsScalarTower R (pdInfinityRing E) V]
  [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing E) (pdAffineIntersection E) S] [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) S] [IsScalarTower (pdInfinityRing E) V S]
  [Algebra V H] [Algebra (WeierstrassCurve.Affine.CoordinateRing E) H] [Algebra U H] [Algebra S H] [Algebra (WeierstrassCurve.Affine.CoordinateRing E) U]
  [IsScalarTower R V H] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing E) H] [IsScalarTower R U H]
  [IsScalarTower R S H] [IsScalarTower R (WeierstrassCurve.Affine.CoordinateRing E) U]
  [IsScalarTower V S H] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing E) S H] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing E) U H]
  (a b : (pdInfinityRing E)) (c d : (WeierstrassCurve.Affine.CoordinateRing E))
  [IsLocalization.Away a (pdAffineIntersection E)] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap (pdInfinityRing E) V a) S]
  [IsLocalization.Away c S] [IsLocalization.Away d U]
  [IsLocalization.Away (c*d) H] [IsLocalization.Away (algebraMap (WeierstrassCurve.Affine.CoordinateRing E) U c) H]
   {V' S' U' H' : Type u} [CommRing V'] [CommRing S']
  [CommRing U'] [CommRing H']
  [Algebra R' V'] [Algebra R' S'] [Algebra R' U'] [Algebra R' H']
  [Algebra (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) S'] [Algebra (pdInfinityRing (E.map (algebraMap R R'))) S'] [Algebra V' S'] [Algebra (pdAffineIntersection (E.map (algebraMap R R'))) S'] [Algebra (pdInfinityRing (E.map (algebraMap R R'))) V']
  [IsScalarTower R' (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) S'] [IsScalarTower R' (pdInfinityRing (E.map (algebraMap R R'))) S'] [IsScalarTower R' V' S']
  [IsScalarTower R' (pdAffineIntersection (E.map (algebraMap R R'))) S'] [IsScalarTower R' (pdInfinityRing (E.map (algebraMap R R'))) V']
  [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) (pdAffineIntersection (E.map (algebraMap R R'))) S'] [IsScalarTower (pdInfinityRing (E.map (algebraMap R R'))) (pdAffineIntersection (E.map (algebraMap R R'))) S'] [IsScalarTower (pdInfinityRing (E.map (algebraMap R R'))) V' S']
  [Algebra V' H'] [Algebra (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) H'] [Algebra U' H'] [Algebra S' H'] [Algebra (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U']
  [IsScalarTower R' V' H'] [IsScalarTower R' (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) H'] [IsScalarTower R' U' H']
  [IsScalarTower R' S' H'] [IsScalarTower R' (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U']
  [IsScalarTower V' S' H'] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) S' H'] [IsScalarTower (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U' H']
  (a' b' : (pdInfinityRing (E.map (algebraMap R R')))) (c' d' : (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))))
  [IsLocalization.Away a' (pdAffineIntersection (E.map (algebraMap R R')))] [IsLocalization.Away b' V']
  [IsLocalization.Away (a'*b') S'] [IsLocalization.Away (algebraMap (pdInfinityRing (E.map (algebraMap R R'))) V' a') S']
  [IsLocalization.Away c' S'] [IsLocalization.Away d' U']
  [IsLocalization.Away (c'*d') H'] [IsLocalization.Away (algebraMap (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U' c') H']
  
  [Algebra R U'] [Algebra R V'] [Algebra R H']
  [IsScalarTower R R' U'] [IsScalarTower R R' V'] [IsScalarTower R R' H']
    (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hab' : IsCoprime a' b') (hcd' : IsCoprime c' d')
    (f : (WeierstrassCurve.Affine.CoordinateRing W) →ₐ[R] U) (g : (pdInfinityRing W) →ₐ[R] V) (h : (pdAffineIntersection W) →ₐ[R] H)
    (hf : ∀ x, h (algebraMap (WeierstrassCurve.Affine.CoordinateRing W) (pdAffineIntersection W) x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (g y))
    (f' : (WeierstrassCurve.Affine.CoordinateRing (W.map (algebraMap R R'))) →ₐ[R'] U') (g' : (pdInfinityRing (W.map (algebraMap R R'))) →ₐ[R'] V') (h' : (pdAffineIntersection (W.map (algebraMap R R'))) →ₐ[R'] H')
    (hf' : ∀ x, h' (algebraMap (WeierstrassCurve.Affine.CoordinateRing (W.map (algebraMap R R'))) (pdAffineIntersection (W.map (algebraMap R R'))) x) = algebraMap U' H' (f' x))
    (hg' : ∀ y, h' (algebraMap (pdInfinityRing (W.map (algebraMap R R'))) (pdAffineIntersection (W.map (algebraMap R R'))) y) = algebraMap V' H' (g' y))
    (p : U →ₐ[R] U') (q : V →ₐ[R] V') (t : H →ₐ[R] H')
    (hp : ∀ x, t (algebraMap U H x) = algebraMap U' H' (p x))
    (hq : ∀ y, t (algebraMap V H y) = algebraMap V' H' (q y))
    (sf : ∀ x, f' ((traceCurveExtension W R').affine x) = p (f x)) (sg : ∀ y, g' ((traceCurveExtension W R').infinity y) = q (g y))
    (sh : ∀ z, h' ((traceCurveExtension W R').both z) = t (h z))
    (sl : ∀ x, algebraMap (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) U' ((traceCurveExtension E R').affine x) = p (algebraMap (WeierstrassCurve.Affine.CoordinateRing E) U x))
    (sm : ∀ y, algebraMap (pdInfinityRing (E.map (algebraMap R R'))) V' ((traceCurveExtension E R').infinity y) = q (algebraMap (pdInfinityRing E) V y))
    (sn : ∀ z, algebraMap S' H' (algebraMap (pdAffineIntersection (E.map (algebraMap R R'))) S' ((traceCurveExtension E R').both z)) = t (algebraMap S H (algebraMap (pdAffineIntersection E) S z)))
    : (transportLiftMatrix (traceTransportBasis W).equiv (traceTransportBasis E).equiv
        (transportDoublePull R (WeierstrassCurve.Affine.CoordinateRing E) (pdInfinityRing E) (pdAffineIntersection E) V S U H a b c d hab hcd f g h hf hg)).map (algebraMap R R') =
      transportLiftMatrix (traceTransportBasis (W.map (algebraMap R R'))).equiv
        ((traceTransportBasis (E.map (algebraMap R R'))).equiv.trans (transportDoubleRefine R' (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R'))) (pdInfinityRing (E.map (algebraMap R R'))) (pdAffineIntersection (E.map (algebraMap R R'))) V' S' U' H' a' b' c' d' hab' hcd'))
        ((transportPureCover f' g' h' hf' hg').homologyMap PUnit.unit PUnit.unit) := by
  exact transport_double_matrix_finite (R := R) (R' := R')
    (B := E.CoordinateRing) (C := pdInfinityRing E) (T := pdAffineIntersection E)
    (B' := (WeierstrassCurve.Affine.CoordinateRing (E.map (algebraMap R R')))) (C' := pdInfinityRing (E.map (algebraMap R R'))) (T' := pdAffineIntersection (E.map (algebraMap R R')))
    (X := W.CoordinateRing) (Y := pdInfinityRing W) (Z := pdAffineIntersection W)
    (X' := (WeierstrassCurve.Affine.CoordinateRing (W.map (algebraMap R R')))) (Y' := pdInfinityRing (W.map (algebraMap R R'))) (Z' := pdAffineIntersection (W.map (algebraMap R R')))
    (U := U) (V := V) (H := H) (S := S) (U' := U') (V' := V') (H' := H') (S' := S')
    a b c d a' b' c' d' hab hcd hab' hcd'
    f g h hf hg f' g' h' hf' hg'
    (traceCurveExtension W R').affine (traceCurveExtension W R').infinity (traceCurveExtension W R').both
    (traceCurveExtension E R').affine (traceCurveExtension E R').infinity (traceCurveExtension E R').both
    p q t (traceCurveExtension W R').left (traceCurveExtension W R').right
    (traceCurveExtension E R').left (traceCurveExtension E R').right
    hp hq sf sg sh sl sm sn (traceTransportBasis W).equiv (traceTransportBasis E).equiv
    (traceTransportBasis (W.map (algebraMap R R'))).equiv (traceTransportBasis (E.map (algebraMap R R'))).equiv
    (trace_transport_basis_scalar W R') (trace_transport_basis_scalar E R')
#print axioms transport_double_matrix_curve
end Q484.Crystal
