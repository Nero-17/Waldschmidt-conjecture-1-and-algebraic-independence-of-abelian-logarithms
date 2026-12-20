import Q484.CrystalFull.TransportGraphMatrix
import Q484.CrystalFull.TransportCohomSquare

namespace Q484.Crystal

variable {k : Type*} [Field k] [CharZero k]
    {X Y Z : WeierstrassCurve k} [X.IsElliptic] [Y.IsElliptic] [Z.IsElliptic]
    {u : Y.toAffine.FunctionField →ₐ[k] Z.toAffine.FunctionField}
    {v : X.toAffine.FunctionField →ₐ[k] Y.toAffine.FunctionField}
    {G : transportH1 Y →ₗ[k] transportH1 Z} {H : transportH1 X →ₗ[k] transportH1 Y}

theorem transportCohomRealizes.comp (hu : transportCohomRealizes Y Z u G)
    (hv : transportCohomRealizes X Y v H) :
    transportCohomRealizes X Z (u.comp v) (G.comp H) := by
  intro p
  have h := transport_generic_comp X.toAffine Y.toAffine Z.toAffine v u (hv p)
    (hu ((traceTransportBasis Y.toAffine).equiv.symm (H ((traceTransportBasis X.toAffine).equiv p))))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem transportCohomRealizes.matrix_comp (hu : transportCohomRealizes Y Z u G)
    (hv : transportCohomRealizes X Y v H) {L : transportH1 X →ₗ[k] transportH1 Z}
    (hl : transportCohomRealizes X Z (u.comp v) L) :
    transportCohomMatrix Z X L = transportCohomMatrix Y X H * transportCohomMatrix Z Y G := by
  rw [transport_cohom_unique X Z hl (hu.comp hv), transport_matrix_comp]

#print axioms transportCohomRealizes.matrix_comp
end Q484.Crystal
