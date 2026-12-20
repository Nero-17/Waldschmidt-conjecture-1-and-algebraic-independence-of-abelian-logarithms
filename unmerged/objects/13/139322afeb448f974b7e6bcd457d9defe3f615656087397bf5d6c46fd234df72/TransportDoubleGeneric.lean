import Q484.CrystalFull.TransportDoubleRead
import Q484.CrystalFull.TransportGenericSquare

namespace Q484.Crystal
universe u
variable {R V S U H : Type u} [Field R] [CharZero R]
  (E W : WeierstrassCurve.Affine R) [E.IsElliptic] [W.IsElliptic]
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

theorem transport_double_generic (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (f : W.CoordinateRing →ₐ[R] U) (g : (pdInfinityRing W) →ₐ[R] V) (h : (pdAffineIntersection W) →ₐ[R] H)
    (hf : ∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (f x))
    (hg : ∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (g y))
    (j : U →ₐ[R] E.FunctionField) (m : W.FunctionField →ₐ[R] E.FunctionField)
    (hf' : j.comp f = m.comp (IsScalarTower.toAlgHom R W.CoordinateRing W.FunctionField))
    (hj : j.comp (IsScalarTower.toAlgHom R E.CoordinateRing U) =
      IsScalarTower.toAlgHom R E.CoordinateRing E.FunctionField)
    (p : R × R) :
    transportGenericPull W E m p
      ((traceTransportBasis E).equiv.symm
        (transportDoublePull R E.CoordinateRing (pdInfinityRing E) (pdAffineIntersection E) V S U H a b c d hab hcd f g h hf hg
          ((traceTransportBasis W).equiv p))) := by
  let q := (traceTransportBasis E).equiv.symm
    (transportDoublePull R E.CoordinateRing (pdInfinityRing E) (pdAffineIntersection E) V S U H a b c d hab hcd f g h hf hg
      ((traceTransportBasis W).equiv p))
  obtain ⟨z,hz⟩ := transport_double_read a b c d hab hcd f g h hf hg
    (traceTransportBasis W) (traceTransportBasis E) p q
      (by unfold q; rw [LinearEquiv.apply_symm_apply])
  exact transport_generic_of_local W E m f j hf' hj p q z hz

end Q484.Crystal
