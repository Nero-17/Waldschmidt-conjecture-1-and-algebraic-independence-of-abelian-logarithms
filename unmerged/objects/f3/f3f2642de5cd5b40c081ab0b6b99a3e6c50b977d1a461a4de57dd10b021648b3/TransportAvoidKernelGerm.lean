import Q484.CrystalFull.TransportPlanePolynomial
import Q484.Crystal.TraceFunctionGerm
import Q484.Crystal.TraceAtlas
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k]
set_option maxHeartbeats 2300000
theorem transport_vertical_germ (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    {B L : Type u} [CommRing B] [CommRing L] (ρ : B →+* k)
    (D : WeierstrassCurve.Affine B) [Algebra D.CoordinateRing L]
    (d : D.CoordinateRing) [IsLocalization.Away d L]
    (F : L →+* E.toAffine.FunctionField)
    (hc : ∀ x, F (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) =
      algebraMap k E.toAffine.FunctionField (ρ x)) :
    ∀ᶠ P in cofinite, ∃ h : L →+* k,
      (∀ x, h (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) = ρ x) ∧
      ∀ z, h z = (A.F P (F z)).coeff 0 := by
  let a := algebraMap D.CoordinateRing L
  let b := F.comp a
  have nd : b d ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit d (S:=L)).map F).ne_zero
  filter_upwards [A.regular (b (traceFrobX D)),A.regular (b (traceFrobY D)),A.regular (b d)⁻¹]
    with P hx hy hi
  let C := traceRegular A.F ({P} : Set E.toAffine.Point)ᶜ
  have reg (z) (hz : 0 ≤ (A.F P z).order) : z ∈ C := by
    intro q hq
    have eq : q = P := by simpa using hq
    exact eq.symm ▸ hz
  have gen (z : D.CoordinateRing) : b z ∈ C := by
    obtain ⟨p,rfl⟩ := transport_plane_affine D z
    let g := eval₂Hom (algebraMap B D.CoordinateRing) ![traceFrobX D,traceFrobY D]
    change b (g p) ∈ C
    induction p using MvPolynomial.induction_on with
    | C x =>
      unfold g
      rw [eval₂Hom_C]
      exact (show b (algebraMap B D.CoordinateRing x) = _ from hc x).symm ▸ C.algebraMap_mem (ρ x)
    | add p q hp hq => rw [map_add,map_add]; exact C.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,map_mul]
      apply C.mul_mem hp
      unfold g
      rw [eval₂Hom_X']
      fin_cases i
      · exact reg _ hx
      · exact reg _ hy
  have all (x : L) : 0 ≤ (A.F P (F x)).order := by
    obtain ⟨⟨z,⟨_,n,rfl⟩⟩,h⟩ := IsLocalization.surj (Submonoid.powers d) x
    change x * a (d^n) = a z at h
    have eq := congrArg F h
    rw [map_mul] at eq
    change F x * b (d^n) = b z at eq
    rw [map_pow] at eq
    have e := (eq_div_iff (pow_ne_zero n nd)).mpr eq
    rw [div_eq_mul_inv,← inv_pow] at e
    rw [e]
    exact (show b z * (b d)⁻¹^n ∈ C from C.mul_mem (gen z) (C.pow_mem (reg _ hi) n)) P (by simp)
  let h : L →+* k := {
    toFun x := (A.F P (F x)).coeff 0
    map_zero' := by simp
    map_one' := by simp
    map_add' x y := by rw [map_add,map_add,HahnSeries.coeff_add]
    map_mul' x y := by rw [map_mul,map_mul,trace_coeff_zero_mul _ _ (all x) (all y)] }
  refine ⟨h,fun x => ?_,fun _ => rfl⟩
  change (A.F P (F _)).coeff 0 = _
  rw [hc,(A.F P).commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same]
#print axioms transport_vertical_germ
end Q484.Crystal
