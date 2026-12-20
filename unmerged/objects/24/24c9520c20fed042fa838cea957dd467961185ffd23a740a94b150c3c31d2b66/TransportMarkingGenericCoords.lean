import Q484.CrystalFull.TransportMarkingLift
import Q484.CrystalFull.TransportChangeCoordinates
namespace Q484.Crystal
open WeierstrassCurve Filter MvPolynomial
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2100000

theorem transport_marking_generic_coords (E W : WeierstrassCurve k)
    [E.IsElliptic] [W.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (e : E.toAffine.Point ≃+ W.toAffine.Point)
    (v : VariableChange k)
    (h : ∀ p : E.toAffine.Point, p ≠ 0 →
        affineCoords W.toAffine (e p) false = traceChangeX v (affineCoords E.toAffine p false) ∧
        affineCoords W.toAffine (e p) true = traceChangeY v (affineCoords E.toAffine p false)
          (affineCoords E.toAffine p true))
    (m : W.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hm : tracePullEval A e.toAddMonoidHom m) :
    let i := algebraMap k E.toAffine.FunctionField
    m (traceGenericX W.toAffine) = (i (↑v.u⁻¹ : k))^2*(traceGenericX E.toAffine-i v.r) ∧
    m (traceGenericY W.toAffine) = (i (↑v.u⁻¹ : k))^3*
      (traceGenericY E.toAffine-i v.s*(traceGenericX E.toAffine-i v.r)-i v.t) := by
  intro i
  haveI : Infinite E.toAffine.Point := infinite_affine_points _
  let P : MvPolynomial Bool k := C (↑v.u⁻¹ : k)^2 * (X false - C v.r)
  let Q : MvPolynomial Bool k := C (↑v.u⁻¹ : k)^3 * (X true - C v.s * (X false - C v.r) - C v.t)
  have nz : ∀ᶠ p : E.toAffine.Point in cofinite, p ≠ 0 := eventually_cofinite.mpr (by simp)
  unfold tracePullEval at hm
  have hx : m (traceGenericX W.toAffine) = aeval (traceFormulaCoords E.toAffine) P := by
    apply trace_function_injective A.F A.regular
    apply Germ.coe_eq.mpr
    filter_upwards [hm,nz,trace_polynomial_formula A P] with p hp hn he
    rw [hp.1,he]
    simpa [P,traceChangeX] using (h p hn).1
  have hy : m (traceGenericY W.toAffine) = aeval (traceFormulaCoords E.toAffine) Q := by
    apply trace_function_injective A.F A.regular
    apply Germ.coe_eq.mpr
    filter_upwards [hm,nz,trace_polynomial_formula A Q] with p hp hn he
    rw [hp.2,he]
    simpa [Q,traceChangeY] using (h p hn).2
  rw [hx,hy]
  simp [P,Q,traceFormulaCoords,i]

end Q484.Crystal
