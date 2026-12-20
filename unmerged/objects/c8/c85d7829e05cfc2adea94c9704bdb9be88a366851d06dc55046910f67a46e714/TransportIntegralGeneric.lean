import Q484.CrystalFull.TransportScalarPullSquare
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R F U : Type u} [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (E : WeierstrassCurve.Affine R) [E.IsElliptic]
  (X : WeierstrassCurve.Affine F) [X.IsElliptic]
  [CommRing U] [Algebra R U] [Algebra E.CoordinateRing U] [IsScalarTower R E.CoordinateRing U]
  [Algebra R X.CoordinateRing] [Algebra R X.FunctionField]
  [IsScalarTower R F X.CoordinateRing] [IsScalarTower R F X.FunctionField]
set_option maxHeartbeats 2400000
theorem transport_integral_generic
    (i : E.CoordinateRing →ₐ[R] X.CoordinateRing)
    (hi : ∀ p, traceScalarDifferentialOfMap F i ((traceTransportBasis E).vector p).val.1.1 =
      ((traceTransportBasis X).vector (algebraMap R F p.1,algebraMap R F p.2)).val.1.1)
    (f : E.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] X.FunctionField)
    (m : X.FunctionField →ₐ[F] X.FunctionField)
    (hf : ∀ x, j (f x) = m (algebraMap X.CoordinateRing X.FunctionField (i x)))
    (hj : ∀ x, j (algebraMap E.CoordinateRing U x) = algebraMap X.CoordinateRing X.FunctionField (i x))
    (p q : R × R) (z : U)
    (hz : pdPull f ((traceTransportBasis E).vector p).val.1.1 -
      KaehlerDifferential.map R R E.CoordinateRing U ((traceTransportBasis E).vector q).val.1.1 =
      D R U z) :
    transportGenericPull X X m (algebraMap R F p.1,algebraMap R F p.2)
      (algebraMap R F q.1,algebraMap R F q.2) := by
  refine ⟨j z,?_⟩
  let k := IsScalarTower.toAlgHom F X.CoordinateRing X.FunctionField
  have h := congrArg (traceScalarDifferentialOfMap F j) hz
  rw [map_sub,traceScalarDifferentialOfMap_D,← transport_pd_tower (B := U),
    transport_scalar_pull_square f (m.comp k) i j hf,
    transport_scalar_pull_square _ k i j hj,hi,hi,← transport_pd_comp] at h
  unfold k at h
  rw [transport_pd_tower,transport_pd_tower] at h
  exact h
#print axioms transport_integral_generic
end Q484.Crystal
