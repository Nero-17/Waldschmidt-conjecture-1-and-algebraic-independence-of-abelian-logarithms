import Q484.CrystalFull.TransportIntegralMapsRead

namespace Q484.Crystal
universe u
variable {R F : Type u} [CommRing R] [Field F] [Algebra R F]
variable (W Z : WeierstrassCurve.Affine R)
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R F))
local notation "N" => WeierstrassCurve.Affine.FunctionField (Z.map (algebraMap R F))
set_option maxHeartbeats 1600000

theorem exception_deuring_target_read_n7
    (i : W.CoordinateRing →ₐ[R] M)
    (hx : i (traceFrobX W) = traceGenericX (W.map (algebraMap R F)))
    (hy : i (traceFrobY W) = traceGenericY (W.map (algebraMap R F)))
    (i₂ : Z.CoordinateRing →ₐ[R] N)
    (hx₂ : i₂ (traceFrobX Z) = traceGenericX (Z.map (algebraMap R F)))
    (hy₂ : i₂ (traceFrobY Z) = traceGenericY (Z.map (algebraMap R F)))
    (u : N →ₐ[F] M) {U : Type u} [CommRing U] [Algebra R U] [Algebra W.CoordinateRing U]
    (a : Z.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] M)
    (hu : ∀ x, j (algebraMap W.CoordinateRing U x) = i x)
    (pa : ∀ x, j (a x) = u (i₂ x)) :
    (∀ x, j (a x) = u (algebraMap (Z.map (algebraMap R F)).CoordinateRing N
      ((traceCurveExtension Z F).affine x))) ∧
    (∀ x, j (algebraMap W.CoordinateRing U x) =
      algebraMap (W.map (algebraMap R F)).CoordinateRing M ((traceCurveExtension W F).affine x)) := by
  have hi := transport_integral_maps_read (F:=F) W (fun _ => rfl) i hx hy
  have hi₂ := transport_integral_maps_read (F:=F) Z (fun _ => rfl) i₂ hx₂ hy₂
  exact ⟨fun x => (pa x).trans (congrArg u (hi₂ x)), fun x => (hu x).trans (hi x)⟩

#print axioms exception_deuring_target_read_n7
end Q484.Crystal
