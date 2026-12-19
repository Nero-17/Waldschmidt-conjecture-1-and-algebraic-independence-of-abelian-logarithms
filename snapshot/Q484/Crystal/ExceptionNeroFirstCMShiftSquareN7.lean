import Q484.Crystal.ExceptionNeroFirstCMShiftTwoN7
import Q484.Crystal.TraceTransportScalarRings
namespace Q484.Crystal.NeroFirstCopy
open Polynomial
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency true
def firstCMShiftIsLift {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
    (W : WeierstrassCurve.Affine O) (V : WeierstrassCurve.Affine K)
    
    (f : W.CoordinateRing →ₐ[O] W.CoordinateRing)
    (g : pdInfinityRing W →ₐ[O] pdInfinityRing W)
    (F : V.CoordinateRing →ₐ[K] V.CoordinateRing)
    (G : pdInfinityRing V →ₐ[K] pdInfinityRing V)
    : Prop :=
    ∃ (a : W.CoordinateRing →ₐ[O] V.CoordinateRing)
      (b : pdInfinityRing W →ₐ[O] pdInfinityRing V)
      (d : pdAffineIntersection W →ₐ[O] pdAffineIntersection V),
      a (traceFrobX W) = traceFrobX V ∧ a (traceFrobY W) = traceFrobY V ∧
      b (traceFrobT W) = traceFrobT V ∧ b (traceFrobZ W) = traceFrobZ V ∧
      (∀ x, d (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
        algebraMap V.CoordinateRing (pdAffineIntersection V) (a x)) ∧
      (∀ x, d (traceTransportOverlapMap W x) = traceTransportOverlapMap V (b x)) ∧
      (∀ x, a (f x) = F (a x)) ∧ (∀ x, b (g x) = G (b x))

theorem firstCMShiftSquare {O K : Type} [CommRing O] [CommRing K] [Algebra O K]
    (W : WeierstrassCurve.Affine O) (V : WeierstrassCurve.Affine K)
    (eq : W.map (algebraMap O K) = V) (u : O)
    (f : W.CoordinateRing →ₐ[O] W.CoordinateRing)
    (g : pdInfinityRing W →ₐ[O] pdInfinityRing W)
    (F : V.CoordinateRing →ₐ[K] V.CoordinateRing)
    (G : pdInfinityRing V →ₐ[K] pdInfinityRing V)
    (fx : f (traceFrobX W) = algebraMap O W.CoordinateRing u * (traceFrobX W + 1))
    (fy : f (traceFrobY W) = traceFrobY W)
    (gt : g (traceFrobT W) = algebraMap O (pdInfinityRing W) u * (traceFrobT W + traceFrobZ W))
    (gz : g (traceFrobZ W) = traceFrobZ W)
    (Fx : F (traceFrobX V) = algebraMap K V.CoordinateRing (algebraMap O K u) * (traceFrobX V + 1))
    (Fy : F (traceFrobY V) = traceFrobY V)
    (Gt : G (traceFrobT V) = algebraMap K (pdInfinityRing V) (algebraMap O K u) * (traceFrobT V + traceFrobZ V))
    (Gz : G (traceFrobZ V) = traceFrobZ V) :
    ∃ (a : W.CoordinateRing →ₐ[O] V.CoordinateRing)
      (b : pdInfinityRing W →ₐ[O] pdInfinityRing V)
      (d : pdAffineIntersection W →ₐ[O] pdAffineIntersection V),
      a (traceFrobX W) = traceFrobX V ∧ a (traceFrobY W) = traceFrobY V ∧
      b (traceFrobT W) = traceFrobT V ∧ b (traceFrobZ W) = traceFrobZ V ∧
      (∀ x, d (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
        algebraMap V.CoordinateRing (pdAffineIntersection V) (a x)) ∧
      (∀ x, d (traceTransportOverlapMap W x) = traceTransportOverlapMap V (b x)) ∧
      (∀ x, a (f x) = F (a x)) ∧ (∀ x, b (g x) = G (b x)) := by
  obtain ⟨a,b,d,ax,ay,bt,bz,da,db⟩ :
      ∃ (a : W.CoordinateRing →ₐ[O] V.CoordinateRing)
        (b : pdInfinityRing W →ₐ[O] pdInfinityRing V)
        (d : pdAffineIntersection W →ₐ[O] pdAffineIntersection V),
        a (traceFrobX W) = traceFrobX V ∧ a (traceFrobY W) = traceFrobY V ∧
        b (traceFrobT W) = traceFrobT V ∧ b (traceFrobZ W) = traceFrobZ V ∧
        (∀ x, d (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
          algebraMap V.CoordinateRing (pdAffineIntersection V) (a x)) ∧
        (∀ x, d (traceTransportOverlapMap W x) = traceTransportOverlapMap V (b x)) := by
    subst V
    exact trace_transport_scalar_rings W K
  refine ⟨a,b,d,ax,ay,bt,bz,da,db,?_,?_⟩
  · have ha : a.comp f = (F.restrictScalars O).comp a := by
      apply AdjoinRoot.algHom_ext'
      · apply Polynomial.algHom_ext
        change a (f (traceFrobX W)) = F (a (traceFrobX W))
        rw [fx,map_mul,a.commutes,map_add,map_one,ax,Fx,
          ← IsScalarTower.algebraMap_apply O K V.CoordinateRing]
      · change a (f (traceFrobY W)) = F (a (traceFrobY W))
        rw [fy,ay,Fy]
    exact fun x => DFunLike.congr_fun ha x
  · have hb : b.comp g = (G.restrictScalars O).comp b := by
      apply AdjoinRoot.algHom_ext'
      · apply Polynomial.algHom_ext
        change b (g (traceFrobT W)) = G (b (traceFrobT W))
        rw [gt,map_mul,b.commutes,map_add,bt,bz,Gt,
          ← IsScalarTower.algebraMap_apply O K (pdInfinityRing V)]
      · change b (g (traceFrobZ W)) = G (b (traceFrobZ W))
        rw [gz,bz,Gz]
    exact fun x => DFunLike.congr_fun hb x
#print axioms firstCMShiftSquare
end Q484.Crystal.NeroFirstCopy