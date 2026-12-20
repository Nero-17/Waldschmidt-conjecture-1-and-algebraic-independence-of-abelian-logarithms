import Q484.CrystalFull.TransportGenericPull

namespace Q484.Crystal
open KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k]
  (X Y : WeierstrassCurve.Affine k) [X.IsElliptic] [Y.IsElliptic]
set_option maxHeartbeats 1800000

theorem transport_pd_tower {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    (w : KaehlerDifferential R A) :
    pdPull (IsScalarTower.toAlgHom R A B) w = KaehlerDifferential.map R R A B w := by
  have hw : w ∈ Submodule.span A (Set.range (D R A)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    rw [pdPull_D,KaehlerDifferential.map_D]
    rfl
  | zero => rw [map_zero,map_zero]
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ h =>
    rw [pdPull_smul,map_smul,h,← algebraMap_smul B a]
    rfl
theorem transport_generic_of_local {U : Type*} [CommRing U] [Algebra k U]
    [Algebra Y.CoordinateRing U] [IsScalarTower k Y.CoordinateRing U]
    (f : X.FunctionField →ₐ[k] Y.FunctionField) (l : X.CoordinateRing →ₐ[k] U)
    (j : U →ₐ[k] Y.FunctionField)
    (hl : j.comp l = f.comp (IsScalarTower.toAlgHom k X.CoordinateRing X.FunctionField))
    (hj : j.comp (IsScalarTower.toAlgHom k Y.CoordinateRing U) =
      IsScalarTower.toAlgHom k Y.CoordinateRing Y.FunctionField)
    (p q : k × k) (z : U)
    (hz : pdPull l ((traceTransportBasis X).vector p).val.1.1 -
      KaehlerDifferential.map k k Y.CoordinateRing U
        ((traceTransportBasis Y).vector q).val.1.1 = D k U z) :
    transportGenericPull X Y f p q := by
  refine ⟨j z,?_⟩
  have h := congrArg (pdPull j) hz
  rw [map_sub,transport_pd_comp,hl,← transport_pd_comp,pdPull_D] at h
  rw [← transport_pd_tower (B := U),transport_pd_comp _ j,hj,
    transport_pd_tower,transport_pd_tower] at h
  exact h
theorem transport_generic_square
    (f : X.FunctionField →ₐ[k] Y.FunctionField)
    (u : X.FunctionField →ₐ[k] X.FunctionField)
    (v : Y.FunctionField →ₐ[k] Y.FunctionField)
    (comm : v.comp f = f.comp u)
    {p q r s t : k × k}
    (hf : transportGenericPull X Y f p q) (hv : transportGenericPull Y Y v q s)
    (hu : transportGenericPull X X u p r) (hg : transportGenericPull X Y f r t) :
    s = t := by
  have e := transport_generic_comp X Y Y f v hf hv
  rw [comm] at e
  exact transport_generic_pull_unique X Y _ e (transport_generic_comp X X Y u f hu hg)

end Q484.Crystal


