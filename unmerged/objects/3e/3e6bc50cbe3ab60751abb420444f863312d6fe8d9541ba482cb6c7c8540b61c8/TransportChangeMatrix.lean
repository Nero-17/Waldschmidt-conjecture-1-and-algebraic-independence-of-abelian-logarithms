import Q484.CrystalFull.TransportChangeCoordinates
import Q484.Crystal.TraceTransportGauge

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (E : WeierstrassCurve R) [E.IsElliptic]
    (v : VariableChange R)
set_option maxHeartbeats 2200000

noncomputable def transportVariableMatrix : Matrix (Fin 2) (Fin 2) R :=
  traceTransportRowMatrix ((traceTransportBasis E.toAffine).equiv.symm.toLinearMap.comp
    ((transportVariablePull E v).comp (traceTransportBasis (v • E).toAffine).equiv.toLinearMap))

theorem transport_change_matrix [Algebra ℚ R] :
    transportVariableMatrix E v = !![(v.u:R),0; (↑v.u⁻¹:R)*v.r, (↑v.u⁻¹:R)] := by
  unfold transportVariableMatrix traceTransportRowMatrix
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,transport_change_coordinates,
    LinearEquiv.symm_apply_apply,zero_mul,one_mul,zero_add,add_zero]

theorem transport_change_short [Algebra ℚ R] (c d : R)
    (hc : 12*c = E.b₂) (hd : 12*d = (v • E).b₂) :
    traceGauge (-d) * transportVariableMatrix E v * traceGauge c =
      !![(v.u:R),0;0,(↑v.u⁻¹:R)] := by
  have unit : IsUnit (12:R) := by
    simpa only [map_ofNat] using
      (show IsUnit (12:ℚ) from isUnit_iff_ne_zero.mpr (by norm_num)).map (algebraMap ℚ R)
  have eq : d = (↑v.u⁻¹:R)^2*(c+v.r) := by
    apply unit.mul_left_cancel
    rw [hd]
    simp only [b₂,variableChange_def] at hc ⊢
    linear_combination -(↑v.u⁻¹:R)^2 * hc
  rw [transport_change_matrix,eq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [traceGauge,Matrix.mul_apply,Fin.sum_univ_two] <;> try ring
  linear_combination -(↑v.u⁻¹:R)*(c+v.r)*v.u.inv_mul

theorem transport_change_det [Algebra ℚ R] :
    (transportVariableMatrix E v).det = 1 := by
  rw [transport_change_matrix,Matrix.det_fin_two]
  simp

end Q484.Crystal
