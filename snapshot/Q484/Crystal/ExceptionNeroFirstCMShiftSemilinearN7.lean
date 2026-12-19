import Q484.Crystal.ExceptionNeroFirstCMShiftSquareN7
import Q484.Crystal.ExceptionNeroFirstCMShiftRealN7
namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 9800000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftSemilinear {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : R) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (eq : algebraMap O R z = u) :
    let W := firstCMCurve z
    let V := firstCMCurve u
    let P := Classical.choose (firstCMShiftReal z hz)
    let Q := Classical.choose (firstCMShiftReal u hu)
    ∃ (a : W.CoordinateRing →ₐ[O] V.CoordinateRing)
      (b : pdInfinityRing W →ₐ[O] pdInfinityRing V)
      (d : pdAffineIntersection W →ₐ[O] pdAffineIntersection V)
      (da : ∀ x, d (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
        algebraMap V.CoordinateRing (pdAffineIntersection V) (a x))
      (db : ∀ x, d (traceTransportOverlapMap W x) = traceTransportOverlapMap V (b x)),
      a (traceFrobX W) = traceFrobX V ∧ a (traceFrobY W) = traceFrobY V ∧
      b (traceFrobT W) = traceFrobT V ∧ b (traceFrobZ W) = traceFrobZ V ∧
      ∀ w, Q.homologyMap () () (traceScalarHomologyOfMaps R a b d da db w) =
        traceScalarHomologyOfMaps R a b d da db (P.homologyMap () () w) := by
  intro W V P Q
  obtain ⟨pu,px,py,pt,pz,pv,pi⟩ := Classical.choose_spec (firstCMShiftReal z hz)
  obtain ⟨qu,qx,qy,qt,qz,qv,qi⟩ := Classical.choose_spec (firstCMShiftReal u hu)
  have h : W.map (algebraMap O R) = V := by
    rw [WeierstrassCurve.ext_iff]
    simp [W,V,firstCMCurve,eq]
  obtain ⟨a,b,d,ax,ay,bt,bz,da,db,fa,gb⟩ := firstCMShiftSquare W V h (z^2)
    (P.left.f ()) (P.right.f ()) (Q.left.f ()) (Q.right.f ()) px py pt pz
    (by rw [map_pow,eq]; exact qx) qy (by rw [map_pow,eq]; exact qt) qz
  letI := trace_transport_overlap_localization W
  refine ⟨a,b,d,da,db,ax,ay,bt,bz,?_⟩
  refine trace_transport_small_maps P Q () () () () (traceFrobY W) (traceFrobZ W)
    a b d a b d id id da db da db ?_ ?_ ?_ ?_ ?_ ?_ pi (fun _ _ => qi)
  · intro i
    cases i
    exact AlgHom.ext fa
  · intro i
    cases i
    exact AlgHom.ext gb
  · rintro ⟨⟩
    exact pu
  · rintro ⟨⟩
    exact pv
  · rintro ⟨⟩
    exact qu
  · rintro ⟨⟩
    exact qv
#print axioms firstCMShiftSemilinear
end Q484.Crystal.NeroFirstCopy