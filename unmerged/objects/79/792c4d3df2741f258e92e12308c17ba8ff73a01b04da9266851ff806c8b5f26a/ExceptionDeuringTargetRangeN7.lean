import Q484.CrystalFull.TransportIntegralMapsRead
import Q484.Crystal.ExceptionDeuringJointOpensN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W Z : WeierstrassCurve.Affine R)
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "N" => WeierstrassCurve.Affine.FunctionField (Z.map (algebraMap R K))
local notation "X₂" => traceGenericX (Z.map (algebraMap R K))
local notation "Y₂" => traceGenericY (Z.map (algebraMap R K))

private theorem firstDeuringTargetPushN7
    {L D : Type} [Field L] [Field D]
    [Algebra R L] [Algebra R D] [Algebra K L] [Algebra K D]
    (m : L →ₐ[K] D)
    (hR : ∀ r : R, m (algebraMap R L r) = algebraMap R D r)
    (X Y : L) (read : Z.CoordinateRing → L)
    (i : Z.CoordinateRing →ₐ[R] L) (g : pdInfinityRing Z →ₐ[R] L)
    (f : pdAffineIntersection Z →ₐ[R] L)
    (ia : ∀ x, f (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = i x)
    (ib : ∀ y, f (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = g y)
    (hx : i (traceFrobX Z) = X) (hy : i (traceFrobY Z) = Y)
    (ht : g (traceFrobT Z) = X / Y) (hz : g (traceFrobZ Z) = Y⁻¹)
    (hr : ∀ x, i x = read x) :
    ∃ (a : Z.CoordinateRing →ₐ[R] D) (b : pdInfinityRing Z →ₐ[R] D)
      (c : pdAffineIntersection Z →ₐ[R] D),
      (∀ x, c (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = a x) ∧
      (∀ y, c (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = b y) ∧
      a (traceFrobX Z) = m X ∧ a (traceFrobY Z) = m Y ∧
      b (traceFrobT Z) = m X / m Y ∧ b (traceFrobZ Z) = (m Y)⁻¹ ∧
      ∀ x, a x = m (read x) := by
  let t : L →ₐ[R] D := { m.toRingHom with commutes' := hR }
  exact ⟨t.comp i,t.comp g,t.comp f,
    fun x => congrArg t (ia x),fun y => congrArg t (ib y),
    congrArg m hx,congrArg m hy,
    (congrArg m ht).trans (map_div₀ m X Y),
    (congrArg m hz).trans (map_inv₀ m Y),fun x => congrArg m (hr x)⟩

theorem firstDeuringTargetRangeN7 (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M) :
    ∃ (i₂ : Z.CoordinateRing →ₐ[R] M) (g₂ : pdInfinityRing Z →ₐ[R] M)
      (f₂ : pdAffineIntersection Z →ₐ[R] M),
      (∀ x, f₂ (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = i₂ x) ∧
      (∀ y, f₂ (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = g₂ y) ∧
      i₂ (traceFrobX Z) = m X₂ ∧ i₂ (traceFrobY Z) = m Y₂ ∧
      g₂ (traceFrobT Z) = m X₂ / m Y₂ ∧ g₂ (traceFrobZ Z) = (m Y₂)⁻¹ ∧
      ∀ x, i₂ x = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
        ((traceCurveExtension Z K).affine x)) := by
  obtain ⟨i₂,g₂,f₂,_,_,_,ia₂,ib₂,hx₂,hy₂',ht₂,hz₂,_,_⟩ :=
    transport_integral_full_range (K:=K) Z (fun _ => rfl) hy₂
  exact firstDeuringTargetPushN7 (K:=K) (L:=N) (D:=M) Z m
    (fun r => m.commutes (algebraMap R K r)) X₂ Y₂
    (fun x => algebraMap (Z.map (algebraMap R K)).CoordinateRing N
      ((traceCurveExtension Z K).affine x))
    i₂ g₂ f₂ ia₂ ib₂ hx₂ hy₂' ht₂ hz₂
    (transport_integral_maps_read (F:=K) Z (fun _ => rfl) i₂ hx₂ hy₂')

#print axioms firstDeuringTargetRangeN7
end Q484.Crystal.NeroFirstCopy

