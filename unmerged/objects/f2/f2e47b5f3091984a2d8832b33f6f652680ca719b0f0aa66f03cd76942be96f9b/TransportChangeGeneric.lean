import Q484.CrystalFull.TransportMarkingGenericCoords
import Q484.CrystalFull.TransportGenericSquare
namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [Field R] [CharZero R] [DecidableEq R] [Infinite R] [IsAlgClosed R] (E : WeierstrassCurve R) (v : VariableChange R)
set_option maxHeartbeats 1800000
noncomputable section

local notation "B" => WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine E)
local notation "C" => pdInfinityRing (WeierstrassCurve.toAffine E)
local notation "TT" => pdAffineIntersection (WeierstrassCurve.toAffine E)
local notation "a" => traceFrobZ (WeierstrassCurve.toAffine E)
local notation "b" => transportChangeDen E v
local notation "V" => Localization.Away (transportChangeDen E v)
local notation "S" => Localization.Away (algebraMap C TT (transportChangeDen E v))

theorem transport_change_generic [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (e : E.toAffine.Point ≃+ (v • E).toAffine.Point)
    (he : ∀ p : E.toAffine.Point, p ≠ 0 →
        affineCoords (v • E).toAffine (e p) false = traceChangeX v (affineCoords E.toAffine p false) ∧
        affineCoords (v • E).toAffine (e p) true = traceChangeY v (affineCoords E.toAffine p false)
          (affineCoords E.toAffine p true))
    (m : (v • E).toAffine.FunctionField →ₐ[R] E.toAffine.FunctionField)
    (hm : tracePullEval A e.toAddMonoidHom m) (p : R × R) :
    transportGenericPull (v • E).toAffine E.toAffine m p
      ((traceTransportBasis E.toAffine).equiv.symm
        (transportVariablePull E v ((traceTransportBasis (v • E).toAffine).equiv p))) := by
  letI : IsLocalization.Away a TT := trace_transport_overlap_localization E.toAffine
  let spec := transport_change_localization (R := R) (T := TT) a b
  letI : Algebra V S := Classical.choose spec
  haveI : IsScalarTower R V S := (Classical.choose_spec spec).1
  haveI : IsScalarTower C V S := (Classical.choose_spec spec).2.1
  haveI : IsLocalization.Away (algebraMap C V a) S := (Classical.choose_spec spec).2.2.1
  haveI : IsLocalization.Away (a*b) S := (Classical.choose_spec spec).2.2.2
  let F := transport_change_diagram E v V S
  let f := Classical.choose F
  let G := Classical.choose_spec F
  let g := Classical.choose G
  let H := Classical.choose_spec G
  let h := Classical.choose H
  have glue := (Classical.choose_spec H).2.2
  let pull : transportH1 (v • E) →ₗ[R] (curveCech R B V S).homology :=
    traceScalarHomologyOfMaps R f g h glue.1 glue.2
  let refineMap := transportRefine R B C TT V S a b (transport_change_coprime E v)
  let P := traceTransportBasis (v • E).toAffine
  let Q := traceTransportBasis E.toAffine
  let q := Q.equiv.symm (transportVariablePull E v (P.equiv p))
  have eq : curveCechForms R B V S (pull (P.equiv p)) =
      refineMap (curveCechForms R B C TT (Q.equiv q)) := by
    unfold q
    rw [LinearEquiv.apply_symm_apply]
    change _ = refineMap (curveCechForms R B C TT ((curveCechForms R B C TT).symm
      (refineMap.symm (curveCechForms R B V S (pull (P.equiv p))))))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  obtain ⟨x,hx⟩ := transport_refine_read a b (transport_change_coprime E v)
    P Q f g h glue.1 glue.2 p q eq
  let j := IsScalarTower.toAlgHom R B E.toAffine.FunctionField
  have e' := transport_marking_generic_coords E (v • E) A e v he m hm
  have fx := (Classical.choose_spec H).1
  have fy := (Classical.choose_spec H).2.1
  have eqf : j.comp f = m.comp (IsScalarTower.toAlgHom R (v • E).toAffine.CoordinateRing
      (v • E).toAffine.FunctionField) := by
    have ex : j (f (traceFrobX (v • E).toAffine)) = m (traceGenericX (v • E).toAffine) := by
      rw [fx,e'.1,map_mul,map_pow,map_sub,j.commutes,j.commutes]
      rfl
    have ey : j (f (traceFrobY (v • E).toAffine)) = m (traceGenericY (v • E).toAffine) := by
      rw [fy,e'.2,map_mul,map_pow,map_sub,map_sub,map_mul,map_sub]
      simp only [j.commutes]
      rfl
    exact AdjoinRoot.algHom_ext' (Polynomial.algHom_ext ex) ey
  have idm : KaehlerDifferential.map R R B B = LinearMap.id := by
    ext y
    change KaehlerDifferential.map R R B B (KaehlerDifferential.D R B y) =
      KaehlerDifferential.D R B y
    rw [KaehlerDifferential.map_D]
    rfl
  exact transport_generic_of_local (v • E).toAffine E.toAffine m f j eqf rfl p q x
    (by rw [idm]; exact hx)

end
end Q484.Crystal
