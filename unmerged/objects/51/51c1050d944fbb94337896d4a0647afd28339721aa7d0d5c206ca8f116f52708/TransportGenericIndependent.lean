import Q484.CrystalFull.TransportAwayIndependent
import Q484.CrystalFull.TransportChangeOmega

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
open scoped nonZeroDivisors
variable {k : Type*} [Field k] [CharZero k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
variable {L : Type*} [Field L] [Algebra k L] [Algebra W.CoordinateRing L]
  [IsScalarTower k W.CoordinateRing L] [IsFractionRing W.CoordinateRing L]
set_option maxHeartbeats 1800000

theorem transport_generic_exact (w : KaehlerDifferential k W.CoordinateRing) (z : L)
    (h : KaehlerDifferential.map k k W.CoordinateRing L w = D k L z) :
    ∃ b : W.CoordinateRing, w = D k W.CoordinateRing b := by
  obtain ⟨δ,hi,hc⟩ := transport_smooth_delta W
  obtain ⟨b,rfl⟩ := transport_primitive_descent W.CoordinateRing⁰ δ _ hc
    (fun s => transport_norm_den W s.val (nonZeroDivisors.ne_zero s.property)) z w h
  rw [← KaehlerDifferential.map_D k k W.CoordinateRing L b] at h
  obtain ⟨s,e⟩ := (IsLocalizedModule.eq_iff_exists W.CoordinateRing⁰
    (KaehlerDifferential.map k k W.CoordinateRing L)).mp h
  refine ⟨b,hi ?_⟩
  change s.val • w = s.val • D k W.CoordinateRing b at e
  apply mul_left_cancel₀ (nonZeroDivisors.ne_zero s.property)
  simpa only [map_smul,smul_eq_mul] using congrArg δ.liftKaehlerDifferential e

theorem transport_generic_unique (p q : k × k) (w : KaehlerDifferential k L) (x y : L)
    (hp : w - KaehlerDifferential.map k k W.CoordinateRing L
      ((traceTransportBasis W).vector p).val.1.1 = D k L x)
    (hq : w - KaehlerDifferential.map k k W.CoordinateRing L
      ((traceTransportBasis W).vector q).val.1.1 = D k L y) :
    p = q := by
  obtain ⟨b,hb⟩ := transport_generic_exact W
    (((traceTransportBasis W).vector p).val.1.1 -
      ((traceTransportBasis W).vector q).val.1.1) (y-x)
    (by rw [map_sub,map_sub,← hq,← hp]; abel)
  rw [trace_affine_basis_vector,trace_affine_basis_vector] at hb
  obtain ⟨h₁,h₂⟩ := trace_transport_affine_independent W (p.1-q.1) (p.2-q.2) b
    (by rw [← hb,sub_smul,sub_smul]; abel)
  exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

end Q484.Crystal
