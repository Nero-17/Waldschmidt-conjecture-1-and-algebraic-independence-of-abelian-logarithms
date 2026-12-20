import Q484.CrystalFull.TransportIntegralGeneric
import Q484.CrystalFull.TransportAffineBasisMap
import Q484.CrystalFull.TransportDoubleRead
import Q484.CrystalFull.TransportGenericSquare

namespace Q484.Crystal
universe u
variable {R V S U H : Type u} [CommRing R] {F : Type u} [Field F] [CharZero F] [Algebra R F]
  (E : WeierstrassCurve.Affine R) [E.IsElliptic]
  [CommRing V] [CommRing S] [CommRing U] [CommRing H]
  [Algebra R V] [Algebra R S] [Algebra R U] [Algebra R H]
  [Algebra E.CoordinateRing S] [Algebra (pdInfinityRing E) S] [Algebra V S] [Algebra (pdAffineIntersection E) S] [Algebra (pdInfinityRing E) V]
  [IsScalarTower R E.CoordinateRing S] [IsScalarTower R (pdInfinityRing E) S] [IsScalarTower R V S]
  [IsScalarTower R (pdAffineIntersection E) S] [IsScalarTower R (pdInfinityRing E) V]
  [IsScalarTower E.CoordinateRing (pdAffineIntersection E) S] [IsScalarTower (pdInfinityRing E) (pdAffineIntersection E) S] [IsScalarTower (pdInfinityRing E) V S]
  [Algebra V H] [Algebra E.CoordinateRing H] [Algebra U H] [Algebra S H] [Algebra E.CoordinateRing U]
  [IsScalarTower R V H] [IsScalarTower R E.CoordinateRing H] [IsScalarTower R U H]
  [IsScalarTower R S H] [IsScalarTower R E.CoordinateRing U]
  [IsScalarTower V S H] [IsScalarTower E.CoordinateRing S H] [IsScalarTower E.CoordinateRing U H]
  (a b : (pdInfinityRing E)) (c d : E.CoordinateRing)
  [IsLocalization.Away a (pdAffineIntersection E)] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap (pdInfinityRing E) V a) S]
  [IsLocalization.Away c S] [IsLocalization.Away d U]
  [IsLocalization.Away (c*d) H] [IsLocalization.Away (algebraMap E.CoordinateRing U c) H]
set_option maxHeartbeats 2400000

theorem transport_double_integral (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (f : E.CoordinateRing →ₐ[R] U) (g : (pdInfinityRing E) →ₐ[R] V) (h : (pdAffineIntersection E) →ₐ[R] H)
    (hf : ∀ x, h (algebraMap E.CoordinateRing (pdAffineIntersection E) x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap (pdInfinityRing E) (pdAffineIntersection E) y) = algebraMap V H (g y))
    (j : U →ₐ[R] (E.map (algebraMap R F)).toAffine.FunctionField)
    (m : (E.map (algebraMap R F)).toAffine.FunctionField →ₐ[F] (E.map (algebraMap R F)).toAffine.FunctionField)
    (hf' : ∀ x, j (f x) = m (algebraMap _ (E.map (algebraMap R F)).toAffine.FunctionField ((traceCurveExtension E F).affine x)))
    (hj : ∀ x, j (algebraMap E.CoordinateRing U x) = algebraMap _ (E.map (algebraMap R F)).toAffine.FunctionField ((traceCurveExtension E F).affine x))
    (p : R × R) :
    let q := (traceTransportBasis E).equiv.symm
      (transportDoublePull R E.CoordinateRing (pdInfinityRing E) (pdAffineIntersection E) V S U H a b c d hab hcd f g h hf hg
        ((traceTransportBasis E).equiv p))
    transportGenericPull (E.map (algebraMap R F)) (E.map (algebraMap R F)) m
      (algebraMap R F p.1,algebraMap R F p.2) (algebraMap R F q.1,algebraMap R F q.2) := by
  intro q
  obtain ⟨z,hz⟩ := transport_double_read a b c d hab hcd f g h hf hg
    (traceTransportBasis E) (traceTransportBasis E) p q
      (by unfold q; rw [LinearEquiv.apply_symm_apply])
  exact transport_integral_generic E (E.map (algebraMap R F)) (traceCurveExtension E F).affine
    (transport_affine_vector_map E F) f j m hf' hj p q z hz
#print axioms transport_double_integral
end Q484.Crystal
