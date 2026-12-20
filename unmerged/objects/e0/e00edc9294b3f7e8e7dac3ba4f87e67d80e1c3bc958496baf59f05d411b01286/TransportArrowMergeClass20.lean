import Q484.Crystal.KahlerAffine
import Q484.CrystalFull.TransportArrowMergeActual20
namespace Q484.Crystal
open KaehlerDifferential
universe u
variable (R : Type u) [CommRing R] {A B C T : Type u}
  [CommRing A] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra A B] [Algebra A C] [Algebra A T] [Algebra B T] [Algebra C T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower R B T] [IsScalarTower R C T]
  [IsScalarTower A B T] [IsScalarTower A C T]
  (a b : A) (hab : IsCoprime a b)
  [IsLocalization.Away a B] [IsLocalization.Away b C]
  [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T]
local notation "Ωm" => KaehlerDifferential.map R R
set_option maxHeartbeats 3000000
include hab in
theorem arrowMergeClass20 {W : WeierstrassCurve.Affine R} [W.IsElliptic]
    {L M J : Type u}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) B C T L M J)
    (i : L) (j : M) (v : R × R) :
    let u := P.oneMap i j ((traceTransportBasis W).vector v).val
    ∃ (s : B) (t : C) (w : Ω[A⁄R]),
      algebraMap B T s - algebraMap C T t = u.2 ∧
      Ωm A B w = u.1.1 - D R B s ∧ Ωm A C w = u.1.2 - D R C t ∧
      curveCechForms R B C T (P.homologyMap i j ((traceTransportBasis W).equiv v)) =
        kahlerAffineEquiv R B C T a b hab (Submodule.Quotient.mk w) := by
  intro u
  obtain ⟨s,t,w,st,wx,wy,_⟩ := arrowMergeActual20 R a b hab P i j v
  refine ⟨s,t,w,st,wx,wy,?_⟩
  obtain ⟨z,hz,eq⟩ := kahlerAffineEquiv_mk R B C T a b hab w
  rw [eq]
  simp only [PrimitiveCover.homologyMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,trace_basis_forms_equiv]
  change Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R B C T) _
    (kahlerTotalSquare R B C T)) (P.cycles i j ((traceTransportBasis W).vector v)) =
    Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  refine ⟨(s,t),Subtype.ext ?_⟩
  change ((D R B s,D R C t),algebraMap B T s - algebraMap C T t) = u - z.val
  change algebraMap B T s - algebraMap C T t = u.2 at st
  change Ωm A B w = u.1.1 - D R B s at wx
  change Ωm A C w = u.1.2 - D R C t at wy
  rw [hz,wx,wy,st]
  exact Prod.ext (Prod.ext (sub_sub_cancel _ _).symm (sub_sub_cancel _ _).symm)
    (sub_zero _).symm
#print axioms arrowMergeClass20
end Q484.Crystal
