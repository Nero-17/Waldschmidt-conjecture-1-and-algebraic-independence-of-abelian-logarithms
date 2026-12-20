import Q484.Crystal.TraceTransportRealizedMaps
import Q484.Crystal.TraceTransportScalarSquares
import Q484.Crystal.TraceTransportFrobAction
import Q484.Crystal.TraceTransportPadicPD

namespace Q484.Crystal
universe u
set_option maxHeartbeats 8000000
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {D₀ : Ideal R} {D₁ : Ideal S} {g : DividedPowers D₀} {d : DividedPowers D₁}
  {A W : WeierstrassCurve.Affine R} [W.IsElliptic] {q N : ℕ}

structure TraceCurveScalar (A : WeierstrassCurve.Affine R) (S : Type u)
    [CommRing S] [Algebra R S] where
  affine : A.CoordinateRing →ₐ[R] (A.map (algebraMap R S)).CoordinateRing
  infinity : pdInfinityRing A →ₐ[R] pdInfinityRing (A.map (algebraMap R S))
  both : pdAffineIntersection A →ₐ[R] pdAffineIntersection (A.map (algebraMap R S))
  x : affine (traceFrobX A) = traceFrobX (A.map (algebraMap R S))
  y : affine (traceFrobY A) = traceFrobY (A.map (algebraMap R S))
  t : infinity (traceFrobT A) = traceFrobT (A.map (algebraMap R S))
  z : infinity (traceFrobZ A) = traceFrobZ (A.map (algebraMap R S))
  left : ∀ a, both (algebraMap A.CoordinateRing (pdAffineIntersection A) a) =
    algebraMap (A.map (algebraMap R S)).CoordinateRing
      (pdAffineIntersection (A.map (algebraMap R S))) (affine a)
  right : ∀ b, both (traceTransportOverlapMap A b) =
    traceTransportOverlapMap (A.map (algebraMap R S)) (infinity b)

noncomputable def TraceCurveScalar.map (f : TraceCurveScalar A S) :=
  traceScalarHomologyOfMaps S f.affine f.infinity f.both f.left f.right

theorem TraceFrobAction.scalar
    (gg : g.IsDPMorphism d (algebraMap R S))
    (P : TraceFrobAction g N A W q)
    (Q : TraceFrobAction d N (A.map (algebraMap R S)) (W.map (algebraMap R S)) q) :
    ∃ (f : TraceCurveScalar A S) (h : TraceCurveScalar W S),
      ∀ w, Q.cover.homologyMap Q.start Q.stop (h.map w) =
        f.map (P.cover.homologyMap P.start P.stop w) := by
  letI := trace_transport_overlap_localization W
  obtain ⟨fU,fV,fT,hU,hV,hT,kU,kV,fx,fy,ft,fz,hx,hy,ht,hz,fu,fv,hu,hv,ku,kv⟩ :=
    trace_transport_scalar_squares_coords D₀ D₁ A W gg.1 q
      P.cover.left.f P.affine P.cover.right.f P.infinity
      Q.cover.left.f Q.affine Q.cover.right.f Q.infinity
  refine ⟨⟨fU,fV,fT,fx,fy,ft,fz,fu,fv⟩,⟨hU,hV,hT,hx,hy,ht,hz,hu,hv⟩,?_⟩
  exact trace_transport_realized_maps P.cover Q.cover P.start P.stop Q.start Q.stop
    gg P.real Q.real W (traceFrobY W) (traceFrobZ W)
    fU fV fT hU hV hT kU kV fu fv hu hv ku kv

end Q484.Crystal
