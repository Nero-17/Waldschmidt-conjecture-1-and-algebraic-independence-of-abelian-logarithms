import Q484.Crystal.TraceTransportShortCancel
import Q484.Crystal.TraceTransportAffineIndependent

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
universe u
variable {R : Type u} [CommRing R] [Algebra ℚ R] (E : WeierstrassCurve R)
    [E.IsElliptic] (v : VariableChange R)
local notation "W" => WeierstrassCurve.toAffine (v • E)
local notation "B" => WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine E)
local notation "ι" => algebraMap R B
set_option maxHeartbeats 2200000

theorem transport_change_omega (f : (W).CoordinateRing →ₐ[R] B)
    (fx : f (traceFrobX W) = (ι (↑v.u⁻¹ : R))^2*(traceFrobX E.toAffine-ι v.r))
    (fy : f (traceFrobY W) = (ι (↑v.u⁻¹ : R))^3*
      (traceFrobY E.toAffine-ι v.s*(traceFrobX E.toAffine-ι v.r)-ι v.t)) :
    pdPull f (traceAffineOmega W) = (v.u : R) • traceAffineOmega E.toAffine := by
  let k := ι (↑v.u⁻¹ : R)
  have ku : k * ι (v.u : R) = 1 := by unfold k; rw [← map_mul,Units.inv_mul,map_one]
  let y := 2*traceFrobY E.toAffine+ι E.a₁*traceFrobX E.toAffine+ι E.a₃
  have ey : f (2*traceFrobY W+algebraMap R (W).CoordinateRing (W).a₁*traceFrobX W+
      algebraMap R (W).CoordinateRing (W).a₃) = k^3*y := by
    simp only [map_add,map_mul,map_ofNat,f.commutes,fx,fy]
    simp only [toAffine,variableChange_def,k,y,map_add,map_mul,map_pow,map_ofNat]
    ring
  have dx := congrArg (pdPull f) (trace_affine_omega_dx W)
  rw [pdPull_D,fx,pdPull_smul,ey] at dx
  have dk : D R B (k^2) = 0 := by unfold k; rw [← map_pow,Derivation.map_algebraMap]
  change D R B (k^2*(traceFrobX E.toAffine-ι v.r)) = _ at dx
  rw [Derivation.leibniz,dk,smul_zero,add_zero,map_sub,Derivation.map_algebraMap,
    sub_zero,trace_affine_omega_dx] at dx
  apply trace_transport_short_cancel E.toAffine
  change y • pdPull f (traceAffineOmega W) = y • ((v.u:R) • traceAffineOmega E.toAffine)
  have e := congrArg (fun z : KaehlerDifferential R B => (ι (v.u:R))^3 • z) dx
  change (ι (v.u:R))^3 • (k^2 • (y • traceAffineOmega E.toAffine)) =
    (ι (v.u:R))^3 • ((k^3*y) • pdPull f (traceAffineOmega W)) at e
  have eq : (ι (v.u:R))^3 * k^2 = ι (v.u:R) := by
    rw [pow_succ',mul_assoc,← mul_pow,mul_comm _ k,ku,one_pow,mul_one]
  rw [← mul_smul,eq,← mul_smul _ (k^3*y),← mul_assoc,← mul_pow,mul_comm _ k,ku,one_pow,one_mul] at e
  rw [← e,algebraMap_smul,smul_comm]

theorem transport_change_vector (f : (W).CoordinateRing →ₐ[R] B)
    (fx : f (traceFrobX W) = (ι (↑v.u⁻¹ : R))^2*(traceFrobX E.toAffine-ι v.r))
    (fy : f (traceFrobY W) = (ι (↑v.u⁻¹ : R))^3*
      (traceFrobY E.toAffine-ι v.s*(traceFrobX E.toAffine-ι v.r)-ι v.t))
    (p q : R × R) (x : B)
    (eq : pdPull f ((traceTransportBasis W).vector p).val.1.1 -
      ((traceTransportBasis E.toAffine).vector q).val.1.1 = D R B x) :
    q = (p.1 * ↑v.u + p.2 * ↑v.u⁻¹ * v.r, p.2 * ↑v.u⁻¹) := by
  have ku : ι (↑v.u⁻¹ : R) * ι (v.u : R) = 1 := by rw [← map_mul,Units.inv_mul,map_one]
  rw [trace_affine_basis_vector,trace_affine_basis_vector,map_add,map_smul,map_smul,
    pdPull_smul,map_neg,fx,transport_change_omega E v f fx fy] at eq
  obtain ⟨h₁,h₂⟩ := trace_transport_affine_independent E.toAffine
    (p.1 * ↑v.u + p.2 * ↑v.u⁻¹ * v.r - q.1) (p.2 * ↑v.u⁻¹ - q.2) x (by
      rw [← eq]
      simp only [← algebraMap_smul B (R := R), map_add,map_mul,map_sub,← mul_smul,← add_smul,← sub_smul]
      congr 1
      linear_combination (ι p.2 * ι (↑v.u⁻¹:R) * (traceFrobX E.toAffine - ι v.r)) * ku)
  exact Prod.ext (sub_eq_zero.mp h₁).symm (sub_eq_zero.mp h₂).symm

end Q484.Crystal

