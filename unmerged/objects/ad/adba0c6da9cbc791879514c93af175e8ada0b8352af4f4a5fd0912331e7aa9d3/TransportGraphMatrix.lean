import Q484.CrystalFull.TransportGraphConjugate
import Q484.CrystalFull.TransportChangeMatrix
namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {k : Type u} [Field k] [CharZero k]
set_option maxHeartbeats 1800000

noncomputable def transportCohomMatrix (D Y : WeierstrassCurve k)
    [D.IsElliptic] [Y.IsElliptic] (F : transportH1 Y →ₗ[k] transportH1 D) :=
  traceTransportRowMatrix ((traceTransportBasis D.toAffine).equiv.symm.toLinearMap.comp
    (F.comp (traceTransportBasis Y.toAffine).equiv.toLinearMap))

theorem transport_matrix_comp (D Y Z : WeierstrassCurve k)
    [D.IsElliptic] [Y.IsElliptic] [Z.IsElliptic]
    (F : transportH1 Y →ₗ[k] transportH1 D) (G : transportH1 Z →ₗ[k] transportH1 Y) :
    transportCohomMatrix D Z (F.comp G) =
      transportCohomMatrix Y Z G * transportCohomMatrix D Y F := by
  unfold transportCohomMatrix
  rw [← traceTransportRowMatrix_comp]
  apply congrArg traceTransportRowMatrix
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]

theorem transport_matrix_conjugate (D Y : WeierstrassCurve k)
    [D.IsElliptic] [Y.IsElliptic] (m : VariableChange k)
    (M : transportH1 Y ≃ₗ[k] transportH1 D)
    (G : Module.End k (transportH1 D)) (H : Module.End k (transportH1 Y))
    (hc : ∀ p : k × k, M ((traceTransportBasis Y.toAffine).equiv p) =
        (traceTransportBasis D.toAffine).equiv
          (p.1 * ↑m.u + p.2 * ↑m.u⁻¹ * m.r, p.2 * ↑m.u⁻¹))
    (eq : ∀ w, G w = M (H (M.symm w))) :
    transportCohomMatrix Y Y H * transportVariableMatrix D m =
      transportVariableMatrix D m * transportCohomMatrix D D G := by
  have mat : transportCohomMatrix D Y M.toLinearMap = transportVariableMatrix D m := by
    rw [transport_change_matrix]
    unfold transportCohomMatrix traceTransportRowMatrix
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,hc,
      LinearEquiv.symm_apply_apply,zero_mul,one_mul,zero_add,add_zero]
  have sq : M.toLinearMap.comp H = G.comp M.toLinearMap := by
    apply LinearMap.ext
    intro w
    change M (H w) = G (M w)
    rw [eq,M.symm_apply_apply]
  rw [← mat,← transport_matrix_comp D Y Y,← transport_matrix_comp D D Y,sq]

end Q484.Crystal
