import Q484.CrystalFull.TransportLiftSquareSource
import Q484.Crystal.TraceTransportCurveScalarUnique
namespace Q484.Crystal
universe u
variable {R S Z : Type u} [CommRing R] [CommRing S] [CommRing Z]
  [Algebra R S] [Algebra R Z] [Algebra S Z] [IsScalarTower R S Z]
set_option maxHeartbeats 2600000
theorem transport_source_overlap (W : WeierstrassCurve.Affine R)
    (L : (W.map (algebraMap R S)).CoordinateRing →ₐ[S] Z)
    (M : pdInfinityRing (W.map (algebraMap R S)) →ₐ[S] Z)
    (h : pdAffineIntersection W →ₐ[R] Z)
    (hl : ∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
      L ((traceCurveExtension W S).affine x))
    (hr : ∀ x, h (traceTransportOverlapMap W x) =
      M ((traceCurveExtension W S).infinity x)) :
    ∃ H : pdAffineIntersection (W.map (algebraMap R S)) →ₐ[S] Z,
      (∀ x, H (algebraMap (W.map (algebraMap R S)).CoordinateRing
        (pdAffineIntersection (W.map (algebraMap R S))) x) = L x) ∧
      (∀ y, H (traceTransportOverlapMap (W.map (algebraMap R S)) y) = M y) ∧
      (∀ z, H ((traceCurveExtension W S).both z) = h z) := by
  let A := W.map (algebraMap R S)
  let e := traceCurveExtension W S
  have hu : IsUnit (L (traceFrobY A)) := by
    change IsUnit (L (traceFrobY (W.map (algebraMap R S))))
    rw [← e.y,← hl]
    exact (IsLocalization.Away.algebraMap_isUnit (traceFrobY W) (S:=pdAffineIntersection W)).map h
  let F : pdAffineIntersection A →+* Z := IsLocalization.Away.lift (traceFrobY A) (g:=L.toRingHom) hu
  have hf (x : A.CoordinateRing) : F (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = L x :=
    IsLocalization.Away.lift_eq (traceFrobY A) (g:=L.toRingHom) hu x
  let H : pdAffineIntersection A →ₐ[S] Z :=
    { F with
      commutes' := fun x => by
        change F (algebraMap S (pdAffineIntersection A) x) = _
        rw [IsScalarTower.algebraMap_apply S A.CoordinateRing (pdAffineIntersection A),hf,L.commutes] }
  have left (x : A.CoordinateRing) : H (algebraMap A.CoordinateRing (pdAffineIntersection A) x) = L x := hf x
  have eq : (H.restrictScalars R).comp e.both = h := by
    apply IsLocalization.algHom_ext (Submonoid.powers (traceFrobY W))
    apply AlgHom.ext
    intro x
    change H (e.both (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) = _
    rw [e.left,left]
    exact (hl x).symm
  have both (x) : H (e.both x) = h x := DFunLike.congr_fun eq x
  have right (x) : H (traceTransportOverlapMap A (e.infinity x)) = M (e.infinity x) := by
    rw [← e.right,both,hr]
  letI := traceTransportOverlapAlgebra A
  letI := trace_transport_overlap_tower A
  have et := right (traceFrobT W)
  have ez := right (traceFrobZ W)
  rw [e.t] at et
  rw [e.z] at ez
  have em : H.comp (IsScalarTower.toAlgHom S (pdInfinityRing A) (pdAffineIntersection A)) = M :=
    trace_infinity_ext A _ _ et ez
  exact ⟨H,left,fun x => DFunLike.congr_fun em x,both⟩
#print axioms transport_source_overlap
end Q484.Crystal
