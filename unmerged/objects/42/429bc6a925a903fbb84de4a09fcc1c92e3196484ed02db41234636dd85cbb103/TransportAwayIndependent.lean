import Q484.CrystalFull.TransportNormDen
import Q484.CrystalFull.TransportSmoothDelta
import Q484.CrystalFull.TransportPrimitiveDescent

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
local notation "A" => WeierstrassCurve.Affine.CoordinateRing W
variable {U : Type*} [CommRing U] [Algebra k U] [Algebra A U] [IsScalarTower k A U]
  (d : A) (hd : d ≠ 0) [IsLocalization.Away d U]
include hd
set_option maxHeartbeats 1800000

theorem transport_exact_away (w : KaehlerDifferential k A) (z : U)
    (h : KaehlerDifferential.map k k A U w = D k U z) :
    ∃ b : A, w = D k A b := by
  obtain ⟨δ,hi,hc⟩ := transport_smooth_delta W
  obtain ⟨P,hp,hdiv⟩ := transport_norm_den W d hd
  obtain ⟨b,rfl⟩ := transport_primitive_away δ _ hc d P hp hdiv z w h
  rw [← KaehlerDifferential.map_D k k A U b] at h
  obtain ⟨⟨_,n,rfl⟩,e⟩ := (IsLocalizedModule.eq_iff_exists (.powers d)
    (KaehlerDifferential.map k k A U)).mp h
  refine ⟨b,hi ?_⟩
  change d^n • w = d^n • D k A b at e
  apply mul_left_cancel₀ (pow_ne_zero n hd)
  simpa only [map_smul,smul_eq_mul] using congrArg δ.liftKaehlerDifferential e

theorem transport_away_independent (u v : k) (z : U)
    (h : KaehlerDifferential.map k k A U
      (u • traceAffineOmega W + v • ((-traceFrobX W) • traceAffineOmega W)) = D k U z) :
    u = 0 ∧ v = 0 := by
  obtain ⟨b,hb⟩ := transport_exact_away W d hd _ z h
  exact trace_transport_affine_independent W u v b hb

end Q484.Crystal

