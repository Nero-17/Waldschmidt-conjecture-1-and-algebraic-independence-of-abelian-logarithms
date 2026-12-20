import Q484.CrystalFull.TransportIntegralMapsGeneric
import Q484.CrystalFull.TransportSourceActual
namespace Q484.Crystal
universe u
variable {R F : Type u} [CommRing R] [Field F] [Algebra R F]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R F))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R F))
set_option maxHeartbeats 1600000
theorem transport_integral_maps_read [Algebra R M]
    (tower : ∀ a : R, algebraMap F M (algebraMap R F a) = algebraMap R M a)
    (i : W.CoordinateRing →ₐ[R] M) (hx : i (traceFrobX W) = traceGenericX G)
    (hy : i (traceFrobY W) = traceGenericY G) :
    ∀ x, i x = algebraMap (W.map (algebraMap R F)).CoordinateRing M ((traceCurveExtension W F).affine x) := by
  let k := IsScalarTower.toAlgHom F (W.map (algebraMap R F)).CoordinateRing M
  let a : W.CoordinateRing →ₐ[R] M :=
    { k.toRingHom.comp (traceCurveExtension W F).affine.toRingHom with
      commutes' := fun x => by
        change k ((traceCurveExtension W F).affine (algebraMap R W.CoordinateRing x)) = _
        rw [AlgHom.commutes,IsScalarTower.algebraMap_apply R F (W.map (algebraMap R F)).CoordinateRing,
          k.commutes,tower] }
  have eq : i = a := by
    apply trace_transport_u_ext W
    · change i (traceFrobX W) = algebraMap (W.map (algebraMap R F)).CoordinateRing M
        ((traceCurveExtension W F).affine (traceFrobX W))
      rw [(traceCurveExtension W F).x]
      exact hx
    · change i (traceFrobY W) = algebraMap (W.map (algebraMap R F)).CoordinateRing M
        ((traceCurveExtension W F).affine (traceFrobY W))
      rw [(traceCurveExtension W F).y]
      exact hy
  exact fun x => DFunLike.congr_fun eq x

theorem transport_integral_maps_actual_read
    (i : W.CoordinateRing →ₐ[R] M) (hx : i (traceFrobX W) = traceGenericX G)
    (hy : i (traceFrobY W) = traceGenericY G)
    (u : M →ₐ[F] M) {U : Type u} [CommRing U] [Algebra R U] [Algebra W.CoordinateRing U]
    (a : W.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] M)
    (hu : ∀ x, j (algebraMap W.CoordinateRing U x) = i x)
    (pa : ∀ x, j (a x) = u (i x)) :
    (∀ x, j (a x) = u (algebraMap (W.map (algebraMap R F)).CoordinateRing M ((traceCurveExtension W F).affine x))) ∧
    (∀ x, j (algebraMap W.CoordinateRing U x) =
      algebraMap (W.map (algebraMap R F)).CoordinateRing M ((traceCurveExtension W F).affine x)) := by
  have hi := transport_integral_maps_read (F:=F) W (fun _ => rfl) i hx hy
  exact ⟨fun x => (pa x).trans (congrArg u (hi x)),fun x => (hu x).trans (hi x)⟩
#print axioms transport_integral_maps_read
#print axioms transport_integral_maps_actual_read
end Q484.Crystal
